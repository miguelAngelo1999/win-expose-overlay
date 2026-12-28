// ExposeOverlay.cs
// Shared 1:1 continuous Mission Control & App Expose overlay (WinExposeOverlay).
// Used by both WinMouseFix and WinTrackpadFix. Pure C# 5.0 / .NET Framework 4.8
// (csc.exe, zero NuGet, zero unsafe code).
//
// The app title (window titles and worker thread names) is parameterized via the
// (Action<string> log, string appTitle) constructor. Mouse-driven hosts set
// SmoothOpenSlewClamp = true to cap per-frame progress so fast button/wheel
// triggers animate smoothly; 1:1 trackpad hosts leave it false to track fingers.
//
// Design & Win32/DWM patterns adapted from two MIT-licensed projects:
//   - gadgetcue/MacDock (https://github.com/gadgetcue/MacDock)
//     Copyright (c) 2026 gadgetcue - MIT License
//     (mac-dock/GestureOverview.cs, mac-dock/Anim.cs: continuous Drive/Settle,
//     appOnly App Expose, critically damped Spring, VsyncDriver refresh pacing,
//     DWM thumbnail fade-out guard before unregister.)
//   - miguelo96/WindowScatter (https://github.com/miguelo96/WindowScatter)
//     Copyright (c) 2025 miguelo96 - MIT License
//     (Thumbnails/WindowAnimationManager.cs, Overlay/DesktopCaptureManager.cs,
//     Overlay/OverlayChromeWindow.cs, WindowTracking/WindowEnumerator.cs:
//     DwmFlush refresh-indexed animation pacing, WorkerW/Progman live desktop
//     thumbnail capture, owned transparent chrome layer above DWM thumbnails,
//     structural Windows 11 window filtering, hung-safe WM_GETICON retrieval,
//     re-registering the selected thumbnail on top during the return flight.)
//
// Note on rounded thumbnails:
//   WindowScatter optionally uses undocumented DwmpCreateSharedThumbnailVisual
//   (dwmapi.dll ordinal 147) with raw COM vtables + C# unsafe pointers. Because
//   WinExposeOverlay builds without /unsafe, this implementation
//   uses standard DwmRegisterThumbnail + DwmUpdateThumbnailProperties combined
//   with an owned UpdateLayeredWindow chrome surface for crisp anti-aliased
//   Apple-blue rounded glow rings, frosted pills, app icons, and close buttons.

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Imaging;
using System.Drawing.Text;
using System.IO;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using System.Windows.Forms;

namespace WinExposeOverlay
{
    public sealed class ExposeOverlay : IDisposable
    {
        // ---- Public configuration defaults ----
        private const int MaxWindows = 30;
        private const int MinWindowSizePx = 50;
        private const double DragWatchdogMs = 1500.0;
        private const double CommitOpenThreshold = 0.35;
        private const double FlickOpenMinProgress = 0.12;
        private const double FlickOpenMinVelocity = 0.6;
        private const double FlickCloseMaxVelocity = -1.2;
        private const double FlickCancelCloseMaxVelocity = 1.2;
        private const double CommitCloseFloor = 0.15;
        private const double CommitOpenCeiling = 0.85;
        private const double MaxAbsReleaseVelocity = 4.0;
        private const double SpringOmega = 20.0;
        private const double SpringZeta = 1.0; // critically damped: zero overshoot bounce
        private const float CloseButtonDiameterDip = 24f;
        private const float RingGapDip = 5f;
        private const float RingRadiusDip = 10f;
        private const float LabelHeightDip = 26f;

        private readonly Action<string> _log;
        private readonly string _appTitle;
        private volatile bool _smoothOpenSlewClamp;
        private readonly object _lifecycleLock = new object();
        private readonly ManualResetEventSlim _uiReady = new ManualResetEventSlim(false);
        private Thread _uiThread;
        private ApplicationContext _appContext;
        private Control _invoker;
        private volatile bool _disposed;
        private volatile bool _isOpen;

        // Latest drag request (lock-free so WH_MOUSE_LL never blocks on Drive()).
        private long _pendingDriveBits = BitConverter.DoubleToInt64Bits(0.0);
        private long _driveSeq;
        private volatile int _lastDriveTick;

        // Active session (owned and mutated on the overlay STA thread unless noted).
        private volatile OverlaySession _session;

        // Wallpaper blur cache (reused across opens until wallpaper/size/theme changes).
        private readonly object _bgLock = new object();
        private Bitmap _cachedBlurredBg;
        private string _cachedWallpaperPath;
        private int _cachedBgWidth;
        private int _cachedBgHeight;
        private bool _cachedBgDark;
        private IntPtr _cachedDesktopHwnd = IntPtr.Zero;

        public bool IsOpen
        {
            get { return _isOpen && !_disposed; }
        }

        public bool IsAppOnly
        {
            get
            {
                OverlaySession s = _session;
                return _isOpen && !_disposed && s != null && s.IsAppOnly;
            }
        }

        // When true (mouse-driven hosts like WinMouseFix), the animation loop caps
        // each frame's progress change (maxProgStep) and the integration dt so a fast
        // button/wheel trigger animates smoothly over ~10-12 compositor frames with no
        // frame-skipping. When false (default), 1:1 trackpad scrubs track fingers 1:1.
        public bool SmoothOpenSlewClamp
        {
            get { return _smoothOpenSlewClamp; }
            set { _smoothOpenSlewClamp = value; }
        }

        internal string AppTitle
        {
            get { return _appTitle; }
        }

        internal bool UseSmoothOpenSlewClamp
        {
            get { return _smoothOpenSlewClamp; }
        }

        public ExposeOverlay(Action<string> log)
            : this(log, "WinExposeOverlay")
        {
        }

        public ExposeOverlay(Action<string> log, string appTitle)
        {
            _log = log;
            string title = appTitle == null ? null : appTitle.Trim();
            _appTitle = string.IsNullOrEmpty(title) ? "WinExposeOverlay" : title;
            StartUiThread();
            PrewarmBackdropAsync();
        }

        private void PrewarmBackdropAsync()
        {
            ThreadPool.QueueUserWorkItem(delegate(object state)
            {
                try
                {
                    ExposeNative.POINT pt;
                    pt.x = 0;
                    pt.y = 0;
                    ExposeNative.GetCursorPos(out pt);
                    MonitorInfo mon = GetMonitorForPoint(pt);
                    // Build small blurred backdrop ahead of time so the first open is instant.
                    GetOrBuildBackdropBitmap(mon.Width, mon.Height, true, false);
                }
                catch
                {
                }
            });
        }

        // ---- Public API ----

        public bool BeginDrag(bool appOnly, bool darkMode)
        {
            if (_disposed || _isOpen)
            {
                return false;
            }

            if (!EnsureUiReady(2000))
            {
                Log("ExposeOverlay: UI thread not ready for BeginDrag");
                return false;
            }

            bool started = false;
            if (Thread.CurrentThread == _uiThread)
            {
                started = BeginInternal(appOnly, darkMode, true, false);
            }
            else
            {
                Control inv = _invoker;
                if (inv == null || inv.IsDisposed)
                {
                    Log("ExposeOverlay: invoker unavailable for BeginDrag");
                    return false;
                }
                try
                {
                    inv.Invoke(new Action(delegate
                    {
                        started = BeginInternal(appOnly, darkMode, true, false);
                    }));
                }
                catch (Exception ex)
                {
                    Log("ExposeOverlay: BeginDrag failed: " + ex.Message);
                    return false;
                }
            }

            return started;
        }

        public void Drive(double progress01)
        {
            if (_disposed || !_isOpen)
            {
                return;
            }

            if (double.IsNaN(progress01) || double.IsInfinity(progress01))
            {
                return;
            }

            // Clamp lower bound slightly negative-proof and cap high overscroll input.
            double clamped = progress01;
            if (clamped < 0.0) clamped = 0.0;
            if (clamped > 2.5) clamped = 2.5;

            Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(clamped));
            _lastDriveTick = Environment.TickCount;
            Interlocked.Increment(ref _driveSeq);

            OverlaySession s = _session;
            if (s != null)
            {
                s.WakeAnim();
            }
        }

        public void EndDrag(double velocityProgressPerSec)
        {
            EndDrag(velocityProgressPerSec, false);
        }

        public void EndDrag(double velocityProgressPerSec, bool isClosingDrag)
        {
            if (_disposed || !_isOpen)
            {
                return;
            }

            double v = velocityProgressPerSec;
            if (double.IsNaN(v) || double.IsInfinity(v))
            {
                v = 0.0;
            }
            if (v > MaxAbsReleaseVelocity) v = MaxAbsReleaseVelocity;
            if (v < -MaxAbsReleaseVelocity) v = -MaxAbsReleaseVelocity;

            long endSeq = Interlocked.Read(ref _driveSeq);

            PostToUi(delegate
            {
                if (Interlocked.Read(ref _driveSeq) > endSeq) return;
                OverlaySession s = _session;
                if (s == null || s.Closing) return;
                // Consume any final Drive sample from this drag (even if AnimLoop
                // already saw it, keep DriveTarget synchronized with the latest
                // closing/opening progress before evaluating commit vs cancel).
                long latestSeq = Interlocked.Read(ref _driveSeq);
                if (latestSeq > s.SettledDriveSeq)
                {
                    double latest = BitConverter.Int64BitsToDouble(Interlocked.Read(ref _pendingDriveBits));
                    s.SetDriveTarget(latest);
                }
                bool open;
                if (isClosingDrag)
                {
                    // P1-7 / QA B2 fix: when dragging an already-open Expose closed (1.0 -> 0.0),
                    // use Math.Min so CurrentProgress lagging above DriveTarget does not
                    // bias the overlay to snap back open after dragging >35% closed.
                    double p = Math.Min(s.CurrentProgress, s.DriveTarget);
                    bool close;
                    if (p <= CommitCloseFloor)
                    {
                        close = true;
                    }
                    else
                    {
                        close = (p <= (1.0 - CommitOpenThreshold) && v < FlickCancelCloseMaxVelocity)
                            || (p <= (1.0 - FlickOpenMinProgress) && v < -FlickOpenMinVelocity);
                    }
                    open = !close;
                }
                else
                {
                    double p = Math.Max(s.CurrentProgress, s.DriveTarget);
                    if (p >= CommitOpenCeiling)
                    {
                        open = true;
                    }
                    else
                    {
                        open = (p >= CommitOpenThreshold && v > FlickCloseMaxVelocity)
                            || (p >= FlickOpenMinProgress && v > FlickOpenMinVelocity);
                    }
                }
                if (isClosingDrag && !open)
                {
                    s.TryPromoteHoveredForClosingDrag(true);
                }
                s.Settle(open, v, true);
            });
        }

        public void Toggle(bool appOnly, bool darkMode)
        {
            if (_disposed)
            {
                return;
            }

            if (!EnsureUiReady(2000))
            {
                Log("ExposeOverlay: UI thread not ready for Toggle");
                return;
            }

            PostToUi(delegate
            {
                if (_disposed) return;
                OverlaySession s = _session;
                if (s != null && !s.Closing)
                {
                    s.Settle(false, 0.0, false);
                    return;
                }
                if (BeginInternal(appOnly, darkMode, false, true))
                {
                    OverlaySession opened = _session;
                    if (opened != null)
                    {
                        opened.Settle(true, 0.0, false);
                    }
                }
            });
        }

        public void Dismiss()
        {
            if (_disposed || !_isOpen)
            {
                return;
            }

            PostToUi(delegate
            {
                OverlaySession s = _session;
                if (s != null && !s.Closing)
                {
                    s.Settle(false, 0.0, false);
                }
            });
        }

        public void Dispose()
        {
            if (_disposed)
            {
                return;
            }
            _disposed = true;
            _isOpen = false;

            Thread t = _uiThread;
            Control inv = _invoker;
            if (inv != null && t != null && t.IsAlive)
            {
                if (Thread.CurrentThread == t)
                {
                    ShutdownOnUiThread();
                }
                else
                {
                    try
                    {
                        inv.BeginInvoke(new Action(ShutdownOnUiThread));
                    }
                    catch
                    {
                    }
                    t.Join(1000);
                }
            }

            _uiReady.Dispose();
        }

        // ---- STA UI Thread Management ----

        private void StartUiThread()
        {
            _uiThread = new Thread(UiThreadMain);
            _uiThread.IsBackground = true;
            _uiThread.Name = _appTitle + "ExposeOverlay";
            _uiThread.SetApartmentState(ApartmentState.STA);
            _uiThread.Start();
        }

        private bool EnsureUiReady(int timeoutMs)
        {
            if (_uiReady.IsSet) return true;
            return _uiReady.Wait(timeoutMs);
        }

        private void PostToUi(Action action)
        {
            Control inv = _invoker;
            if (inv == null || _disposed) return;
            if (Thread.CurrentThread == _uiThread)
            {
                action();
                return;
            }
            try
            {
                inv.BeginInvoke(action);
            }
            catch
            {
            }
        }

        private void UiThreadMain()
        {
            try
            {
                Control host = new Control();
                host.CreateControl();
                IntPtr forceHandle = host.Handle;
                GC.KeepAlive(forceHandle);
                _invoker = host;
                _appContext = new ApplicationContext();
                _uiReady.Set();
                Application.Run(_appContext);
            }
            catch (Exception ex)
            {
                Log("ExposeOverlay: UI thread error: " + ex.Message);
                _uiReady.Set();
            }
            finally
            {
                ForceCleanupSession();
                DisposeBgCache();
                if (_invoker != null)
                {
                    try { _invoker.Dispose(); } catch { }
                    _invoker = null;
                }
                if (_appContext != null)
                {
                    try { _appContext.Dispose(); } catch { }
                    _appContext = null;
                }
            }
        }

        private void ShutdownOnUiThread()
        {
            ForceCleanupSession();
            DisposeBgCache();
            if (_appContext != null)
            {
                _appContext.ExitThread();
            }
        }

        private void ForceCleanupSession()
        {
            OverlaySession s = _session;
            _session = null;
            _isOpen = false;
            if (s != null)
            {
                s.ForceCloseImmediate();
            }
        }

        private void DisposeBgCache()
        {
            lock (_bgLock)
            {
                if (_cachedBlurredBg != null)
                {
                    _cachedBlurredBg.Dispose();
                    _cachedBlurredBg = null;
                }
                _cachedWallpaperPath = null;
            }
        }

        private void Log(string message)
        {
            if (_log != null)
            {
                try { _log(message); } catch { }
            }
        }

        // ---- Session Start ----

        private bool BeginInternal(bool appOnly, bool darkMode, bool startDriven, bool startOpen)
        {
            if (_disposed)
            {
                return false;
            }

            lock (_lifecycleLock)
            {
                if (_session != null && !_session.Closing)
                {
                    return false;
                }
                if (_session != null)
                {
                    _session.ForceCloseImmediate();
                    _session = null;
                }
            }

            Bitmap blurredBg = null;
            OverlaySession session = null;
            try
            {
                Stopwatch sw = Stopwatch.StartNew();
                IntPtr previousFg = ExposeNative.GetForegroundWindow();
                uint fgPid = 0;
                if (previousFg != IntPtr.Zero)
                {
                    ExposeNative.GetWindowThreadProcessId(previousFg, out fgPid);
                }

                ExposeNative.POINT cursor;
                cursor.x = 0;
                cursor.y = 0;
                ExposeNative.GetCursorPos(out cursor);
                MonitorInfo mon = GetMonitorForPoint(cursor);
                double dpiScale = GetDpiScale(mon.Handle);
                double refreshDt = GetDisplayDt(mon.DeviceName);

                List<WindowCandidate> candidates = EnumerateEligibleWindows(mon, appOnly, fgPid);
                if (candidates == null || candidates.Count == 0)
                {
                    Log(appOnly
                        ? "ExposeOverlay: no eligible windows for App Expose"
                        : "ExposeOverlay: no eligible windows for Mission Control");
                    return false;
                }

                string appName = string.Empty;
                int activeCandidateCount = 0;
                if (candidates != null)
                {
                    for (int i = 0; i < candidates.Count; i++)
                    {
                        WindowCandidate c = candidates[i];
                        if (c != null && !c.IsBackgroundOnly)
                        {
                            if (activeCandidateCount == 0 && appOnly)
                            {
                                appName = c.ProcessName ?? string.Empty;
                            }
                            activeCandidateCount++;
                        }
                    }
                }
                if (activeCandidateCount == 0)
                {
                    Log(appOnly
                        ? "ExposeOverlay: no eligible windows for App Expose"
                        : "ExposeOverlay: no eligible windows for Mission Control");
                    return false;
                }

                blurredBg = GetOrBuildBackdropBitmap(mon.Width, mon.Height, darkMode, true);
                IntPtr desktopHwnd = GetDesktopWindowHandle();

                Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(0.0));
                _lastDriveTick = Environment.TickCount;

                session = new OverlaySession(
                    this,
                    mon,
                    dpiScale,
                    refreshDt,
                    darkMode,
                    appOnly,
                    appName,
                    previousFg,
                    startDriven,
                    startOpen,
                    candidates,
                    desktopHwnd,
                    blurredBg);
                blurredBg = null;

                if (!session.InitializeAndShow())
                {
                    session.ForceCloseImmediate();
                    session = null;
                    return false;
                }

                _session = session;
                session = null;
                _isOpen = true;
                sw.Stop();
                Log(string.Format(
                    "ExposeOverlay: opened in {0}ms ({1}, {2} windows, bgWindows={3}, taskbarThumb={4}, {5}x{6} @ {7:F0}% DPI, desktopThumb={8}, blurredBg={9})",
                    sw.ElapsedMilliseconds,
                    appOnly ? ("App Expose: " + appName) : "Mission Control",
                    _session.ActiveItemCount,
                    _session.BackgroundItemCount,
                    _session.HasTaskbarThumbnail,
                    mon.Width,
                    mon.Height,
                    dpiScale * 100.0,
                    _session.HasDesktopThumbnail,
                    _session.HasBlurredBg));
                if (!string.IsNullOrEmpty(_session.LastLayoutSummary))
                {
                    Log(_session.LastLayoutSummary);
                }
                if (!string.IsNullOrEmpty(_session.LastSourceSummary))
                {
                    Log(_session.LastSourceSummary);
                }
                return true;
            }
            catch (Exception ex)
            {
                Log("ExposeOverlay: BeginInternal exception: " + ex.ToString());
                if (session != null)
                {
                    try { session.ForceCloseImmediate(); } catch { }
                    session = null;
                }
                if (blurredBg != null)
                {
                    try { blurredBg.Dispose(); } catch { }
                    blurredBg = null;
                }
                ForceCleanupSession();
                return false;
            }
        }

        internal static void ComputeThumbnailSourceRectForTest(
            int outerL, int outerT, int outerR, int outerB,
            int visL, int visT, int visR, int visB,
            int srcCx, int srcCy,
            bool useOuterCrop,
            out int outL, out int outT, out int outR, out int outB)
        {
            ExposeNative.RECT outer = new ExposeNative.RECT
            {
                Left = outerL,
                Top = outerT,
                Right = outerR,
                Bottom = outerB
            };
            ExposeNative.SIZE sz = new ExposeNative.SIZE { cx = srcCx, cy = srcCy };
            ExposeNative.RECT r = OverlaySession.ComputeThumbnailSourceRect(
                outer, visL, visT, visR, visB, sz, useOuterCrop);
            outL = r.Left;
            outT = r.Top;
            outR = r.Right;
            outB = r.Bottom;
        }

        private void OnSessionClosed(OverlaySession closedSession)
        {
            if (_session == closedSession)
            {
                _session = null;
                _isOpen = false;
            }
        }

        // ---- Window Enumeration & Structural Filtering (WindowScatter + MacDock) ----

        private static readonly HashSet<string> ExcludedClasses = new HashSet<string>(StringComparer.Ordinal)
        {
            "Progman",
            "WorkerW",
            "Shell_TrayWnd",
            "Shell_SecondaryTrayWnd",
            "Windows.UI.Core.CoreWindow",
            "XamlExplorerHostIslandWindow",
            "TopLevelWindowForOverflowXamlIsland",
            "NotifyIconOverflowWindow",
            "DV2ControlHost",
            "Windows.UI.Input.InputSite.WindowClass"
        };

        private static readonly HashSet<string> ExcludedTitles = new HashSet<string>(StringComparer.Ordinal)
        {
            "NVIDIA GeForce Overlay",
            "Default IME",
            "MSCTFIME UI",
            "GDI+ Window",
            "Program Manager"
        };

        private List<WindowCandidate> EnumerateEligibleWindows(MonitorInfo monitor, bool appOnly, uint foregroundPid)
        {
            List<WindowCandidate> result = new List<WindowCandidate>();
            Dictionary<uint, string> procNames = new Dictionary<uint, string>();
            uint ownPid = (uint)Process.GetCurrentProcess().Id;
            int activeCount = 0;
            int bgCount = 0;

            if (appOnly && foregroundPid == 0)
            {
                return result;
            }

            // EnumWindows returns top-to-bottom Z-order.
            ExposeNative.EnumWindows(delegate(IntPtr h, IntPtr lParam)
            {
                try
                {
                    if (!ExposeNative.IsWindowVisible(h))
                    {
                        return true;
                    }
                    // Exclude minimized windows: like MacDock/GestureOverview and
                    // WindowScatter/WindowEnumerator, minimized windows live at
                    // (-32000,-32000) and have no on-screen source rect to animate from.
                    if (ExposeNative.IsIconic(h))
                    {
                        return true;
                    }

                    int titleLen = ExposeNative.GetWindowTextLength(h);
                    if (titleLen <= 0)
                    {
                        return true;
                    }

                    int exStyle = ExposeNative.GetWindowLong(h, ExposeNative.GWL_EXSTYLE);
                    bool isAppWindow = (exStyle & ExposeNative.WS_EX_APPWINDOW) != 0;
                    if (!isAppWindow)
                    {
                        if ((exStyle & ExposeNative.WS_EX_TOOLWINDOW) != 0)
                        {
                            return true;
                        }
                        if ((exStyle & ExposeNative.WS_EX_NOACTIVATE) != 0)
                        {
                            return true;
                        }
                        if (ExposeNative.GetWindow(h, ExposeNative.GW_OWNER) != IntPtr.Zero)
                        {
                            return true;
                        }
                    }

                    // Critical on Windows 11: hides suspended UWP windows & other Virtual Desktops.
                    int cloaked = 0;
                    if (ExposeNative.DwmGetWindowAttributeInt(h, ExposeNative.DWMWA_CLOAKED, out cloaked, 4) == 0 && cloaked != 0)
                    {
                        return true;
                    }

                    uint pid = 0;
                    ExposeNative.GetWindowThreadProcessId(h, out pid);
                    bool isBgOnly = appOnly && (pid != foregroundPid);
                    if (!isBgOnly && activeCount >= MaxWindows)
                    {
                        return true;
                    }
                    if (isBgOnly && bgCount >= MaxWindows)
                    {
                        return true;
                    }

                    // Skip our own overlay/helper windows (never skip foreground Settings if user opened it).
                    OverlaySession existingSession = _session;
                    if (pid == ownPid && existingSession != null && existingSession.OwnsHandle(h))
                    {
                        return true;
                    }

                    string className = GetWindowClass(h);
                    if (ExcludedClasses.Contains(className))
                    {
                        return true;
                    }

                    string title = GetWindowTitle(h, titleLen);
                    if (string.IsNullOrWhiteSpace(title) || ExcludedTitles.Contains(title))
                    {
                        return true;
                    }

                    ExposeNative.RECT outerRect;
                    if (!ExposeNative.GetWindowRect(h, out outerRect))
                    {
                        return true;
                    }
                    ExposeNative.RECT frameRect;
                    if (ExposeNative.DwmGetWindowAttributeRect(h, ExposeNative.DWMWA_EXTENDED_FRAME_BOUNDS, out frameRect, Marshal.SizeOf(typeof(ExposeNative.RECT))) != 0)
                    {
                        frameRect = outerRect;
                    }

                    int fw = frameRect.Right - frameRect.Left;
                    int fh = frameRect.Bottom - frameRect.Top;
                    if (fw < MinWindowSizePx || fh < MinWindowSizePx)
                    {
                        return true;
                    }

                    // Verify overlap with the target monitor rectangle (accepting straddling windows
                    // with >= 10% of their area or at least 60x60 px visible on this monitor).
                    int interL = Math.Max(frameRect.Left, monitor.Left);
                    int interT = Math.Max(frameRect.Top, monitor.Top);
                    int interR = Math.Min(frameRect.Right, monitor.Right);
                    int interB = Math.Min(frameRect.Bottom, monitor.Bottom);
                    int interW = interR - interL;
                    int interH = interB - interT;
                    if (interW <= 0 || interH <= 0)
                    {
                        return true;
                    }
                    double winArea = (double)fw * (double)fh;
                    double interArea = (double)interW * (double)interH;
                    bool meetsOverlap = (winArea > 0.0 && (interArea / winArea) >= 0.10)
                        || (interW >= 60 && interH >= 60);
                    if (!meetsOverlap)
                    {
                        return true;
                    }

                    int visL = Math.Max(frameRect.Left, outerRect.Left);
                    int visT = Math.Max(frameRect.Top, outerRect.Top);
                    int visR = Math.Min(frameRect.Right, outerRect.Right);
                    int visB = Math.Min(frameRect.Bottom, outerRect.Bottom);
                    if (visR <= visL || visB <= visT)
                    {
                        visL = frameRect.Left;
                        visT = frameRect.Top;
                        visR = frameRect.Right;
                        visB = frameRect.Bottom;
                    }

                    string procName = GetProcessName(pid, procNames);
                    WindowCandidate cand = new WindowCandidate();
                    cand.Handle = h;
                    cand.ProcessId = pid;
                    cand.Title = title.Trim();
                    cand.ProcessName = string.IsNullOrEmpty(procName) ? "App" : procName;
                    cand.OuterRect = outerRect;
                    cand.FrameRect = frameRect;
                    cand.IsBackgroundOnly = isBgOnly;
                    cand.SourceRect = new ExposeNative.RECT
                    {
                        Left = Math.Max(0, visL - outerRect.Left),
                        Top = Math.Max(0, visT - outerRect.Top),
                        Right = Math.Max(0, visL - outerRect.Left) + Math.Max(1, visR - visL),
                        Bottom = Math.Max(0, visT - outerRect.Top) + Math.Max(1, visB - visT)
                    };
                    cand.FromRect = new RectangleF(
                        visL - monitor.Left,
                        visT - monitor.Top,
                        Math.Max(1, visR - visL),
                        Math.Max(1, visB - visT));
                    result.Add(cand);
                    if (isBgOnly) bgCount++;
                    else activeCount++;
                }
                catch
                {
                }
                return appOnly ? (activeCount < MaxWindows || bgCount < MaxWindows) : (activeCount < MaxWindows);
            }, IntPtr.Zero);

            return result;
        }

        private static string GetWindowTitle(IntPtr h, int hintLen)
        {
            StringBuilder sb = new StringBuilder(Math.Max(256, hintLen + 2));
            int n = ExposeNative.GetWindowText(h, sb, sb.Capacity);
            return n > 0 ? sb.ToString(0, n) : string.Empty;
        }

        private static string GetWindowClass(IntPtr h)
        {
            StringBuilder sb = new StringBuilder(128);
            int n = ExposeNative.GetClassName(h, sb, sb.Capacity);
            return n > 0 ? sb.ToString(0, n) : string.Empty;
        }

        private static string GetProcessName(uint pid, Dictionary<uint, string> cache)
        {
            string cached;
            if (cache.TryGetValue(pid, out cached))
            {
                return cached;
            }
            string name = string.Empty;
            IntPtr hProc = ExposeNative.OpenProcess(ExposeNative.PROCESS_QUERY_LIMITED_INFORMATION, false, pid);
            if (hProc != IntPtr.Zero)
            {
                try
                {
                    StringBuilder sb = new StringBuilder(1024);
                    int size = sb.Capacity;
                    if (ExposeNative.QueryFullProcessImageName(hProc, 0, sb, ref size) && size > 0)
                    {
                        name = Path.GetFileNameWithoutExtension(sb.ToString(0, size));
                    }
                }
                finally
                {
                    ExposeNative.CloseHandle(hProc);
                }
            }
            cache[pid] = name;
            return name;
        }

        // ---- Desktop Handle & Blurred Wallpaper Backdrop ----

        // Borrowed from WindowScatter/Overlay/DesktopCaptureManager.cs (MIT).
        private IntPtr GetDesktopWindowHandle()
        {
            if (_cachedDesktopHwnd != IntPtr.Zero && ExposeNative.IsWindow(_cachedDesktopHwnd))
            {
                return _cachedDesktopHwnd;
            }

            IntPtr progman = ExposeNative.FindWindow("Progman", null);
            if (progman == IntPtr.Zero)
            {
                return IntPtr.Zero;
            }

            IntPtr ignored;
            ExposeNative.SendMessageTimeout(progman, 0x052C, IntPtr.Zero, IntPtr.Zero, 0, 250, out ignored);

            IntPtr workerW = IntPtr.Zero;
            ExposeNative.EnumWindows(delegate(IntPtr hwnd, IntPtr lParam)
            {
                if (ExposeNative.FindWindowEx(hwnd, IntPtr.Zero, "SHELLDLL_DefView", null) != IntPtr.Zero)
                {
                    workerW = ExposeNative.FindWindowEx(IntPtr.Zero, hwnd, "WorkerW", null);
                    return false;
                }
                return true;
            }, IntPtr.Zero);

            _cachedDesktopHwnd = workerW != IntPtr.Zero ? workerW : progman;
            return _cachedDesktopHwnd;
        }

        // P0-4 fix: return an independent clone per OverlaySession when returnClone==true
        // so concurrent Prewarm/theme/wallpaper cache refreshes can never dispose a Bitmap
        // that a live OverlaySession is still painting.
        private Bitmap GetOrBuildBackdropBitmap(int width, int height, bool darkMode, bool returnClone)
        {
            if (width <= 0 || height <= 0) return null;
            string wpPath = GetWallpaperPath();
            lock (_bgLock)
            {
                if (_cachedBlurredBg != null
                    && _cachedBgWidth == width
                    && _cachedBgHeight == height
                    && _cachedBgDark == darkMode
                    && string.Equals(_cachedWallpaperPath, wpPath, StringComparison.OrdinalIgnoreCase))
                {
                    return returnClone ? (Bitmap)_cachedBlurredBg.Clone() : null;
                }
            }

            Bitmap built = BuildBlurredBackdrop(wpPath, width, height, darkMode);
            if (built != null)
            {
                lock (_bgLock)
                {
                    if (_cachedBlurredBg != null
                        && _cachedBgWidth == width
                        && _cachedBgHeight == height
                        && _cachedBgDark == darkMode
                        && string.Equals(_cachedWallpaperPath, wpPath, StringComparison.OrdinalIgnoreCase))
                    {
                        built.Dispose();
                        return returnClone ? (Bitmap)_cachedBlurredBg.Clone() : null;
                    }
                    if (_cachedBlurredBg != null)
                    {
                        _cachedBlurredBg.Dispose();
                    }
                    _cachedBlurredBg = built;
                    _cachedWallpaperPath = wpPath;
                    _cachedBgWidth = width;
                    _cachedBgHeight = height;
                    _cachedBgDark = darkMode;
                    return returnClone ? (Bitmap)_cachedBlurredBg.Clone() : null;
                }
            }
            return null;
        }

        private static string GetWallpaperPath()
        {
            try
            {
                StringBuilder sb = new StringBuilder(512);
                if (ExposeNative.SystemParametersInfo(ExposeNative.SPI_GETDESKWALLPAPER, (uint)sb.Capacity, sb, 0))
                {
                    string p = sb.ToString();
                    if (!string.IsNullOrEmpty(p) && File.Exists(p))
                    {
                        return p;
                    }
                }
            }
            catch
            {
            }
            return null;
        }

        // Builds the Expose backdrop at <=1280px wide (upscaled seamlessly by
        // PaintHostBackground) by drawing the crisp, unblurred wallpaper at full
        // brightness with HighQualityBicubic cover-fit over a dark/light gradient
        // fallback. macOS-faithful: no downscale blur, no scrim, no vignette.
        private static Bitmap BuildBlurredBackdrop(string wallpaperPath, int width, int height, bool darkMode)
        {
            const int MaxBackdropWidth = 1280;
            int bw = width;
            int bh = height;
            if (bw > MaxBackdropWidth)
            {
                bh = Math.Max(16, (int)Math.Round((double)height * MaxBackdropWidth / Math.Max(1, width)));
                bw = MaxBackdropWidth;
            }
            Bitmap canvas = new Bitmap(bw, bh, PixelFormat.Format32bppPArgb);
            try
            {
                using (Graphics g = Graphics.FromImage(canvas))
                {
                    Color topColor = darkMode ? Color.FromArgb(20, 24, 34) : Color.FromArgb(224, 230, 240);
                    Color botColor = darkMode ? Color.FromArgb(10, 12, 18) : Color.FromArgb(196, 205, 220);
                    using (LinearGradientBrush grad = new LinearGradientBrush(
                        new Rectangle(0, 0, bw, bh), topColor, botColor, LinearGradientMode.Vertical))
                    {
                        g.FillRectangle(grad, 0, 0, bw, bh);
                    }

                    if (!string.IsNullOrEmpty(wallpaperPath))
                    {
                        try
                        {
                            using (Image src = Image.FromFile(wallpaperPath))
                            {
                                // macOS-faithful: draw the crisp, unblurred wallpaper at full
                                // brightness (no downscale/blur, no scrim, no vignette).
                                g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                                float coverScale = Math.Max(bw / (float)src.Width, bh / (float)src.Height);
                                float dw = src.Width * coverScale;
                                float dh = src.Height * coverScale;
                                g.DrawImage(src, (bw - dw) * 0.5f, (bh - dh) * 0.5f, dw, dh);
                            }
                        }
                        catch
                        {
                            // Keep gradient fallback if image codec fails.
                        }
                    }
                }
                return canvas;
            }
            catch
            {
                canvas.Dispose();
                return null;
            }
        }

        // ---- Monitor & Display Helpers ----

        private struct MonitorInfo
        {
            public IntPtr Handle;
            public int Left, Top, Right, Bottom;
            public int WorkLeft, WorkTop, WorkRight, WorkBottom;
            public bool IsPrimary;
            public string DeviceName;
            public int Width { get { return Right - Left; } }
            public int Height { get { return Bottom - Top; } }
        }

        private static MonitorInfo GetMonitorForPoint(ExposeNative.POINT pt)
        {
            IntPtr hMon = ExposeNative.MonitorFromPoint(pt, ExposeNative.MONITOR_DEFAULTTONEAREST);
            ExposeNative.MONITORINFOEX mi = new ExposeNative.MONITORINFOEX();
            mi.cbSize = Marshal.SizeOf(typeof(ExposeNative.MONITORINFOEX));
            if (hMon != IntPtr.Zero && ExposeNative.GetMonitorInfo(hMon, ref mi))
            {
                MonitorInfo info = new MonitorInfo();
                info.Handle = hMon;
                info.Left = mi.rcMonitor.Left;
                info.Top = mi.rcMonitor.Top;
                info.Right = mi.rcMonitor.Right;
                info.Bottom = mi.rcMonitor.Bottom;
                info.WorkLeft = mi.rcWork.Left;
                info.WorkTop = mi.rcWork.Top;
                info.WorkRight = mi.rcWork.Right;
                info.WorkBottom = mi.rcWork.Bottom;
                info.IsPrimary = (mi.dwFlags & 1u) != 0;
                info.DeviceName = mi.szDevice;
                return info;
            }
            Screen ps = Screen.PrimaryScreen;
            MonitorInfo fb = new MonitorInfo();
            fb.Handle = hMon;
            if (ps != null)
            {
                fb.Left = ps.Bounds.Left;
                fb.Top = ps.Bounds.Top;
                fb.Right = ps.Bounds.Right;
                fb.Bottom = ps.Bounds.Bottom;
                fb.WorkLeft = ps.WorkingArea.Left;
                fb.WorkTop = ps.WorkingArea.Top;
                fb.WorkRight = ps.WorkingArea.Right;
                fb.WorkBottom = ps.WorkingArea.Bottom;
                fb.IsPrimary = true;
                fb.DeviceName = ps.DeviceName ?? string.Empty;
            }
            else
            {
                Rectangle vs = SystemInformation.VirtualScreen;
                int vw = vs.Width > 0 ? vs.Width : 1920;
                int vh = vs.Height > 0 ? vs.Height : 1080;
                fb.Left = vs.Left;
                fb.Top = vs.Top;
                fb.Right = vs.Left + vw;
                fb.Bottom = vs.Top + vh;
                fb.WorkLeft = fb.Left;
                fb.WorkTop = fb.Top;
                fb.WorkRight = fb.Right;
                fb.WorkBottom = fb.Bottom;
                fb.IsPrimary = true;
                fb.DeviceName = string.Empty;
            }
            return fb;
        }

        private static double GetDpiScale(IntPtr hMon)
        {
            if (hMon != IntPtr.Zero)
            {
                try
                {
                    uint dx = 0, dy = 0;
                    if (ExposeNative.GetDpiForMonitor(hMon, ExposeNative.MDT_EFFECTIVE_DPI, out dx, out dy) == 0 && dx >= 72 && dx <= 480)
                    {
                        return dx / 96.0;
                    }
                }
                catch
                {
                }
            }
            return 1.0;
        }

        private static double GetDisplayDt(string deviceName)
        {
            if (string.IsNullOrEmpty(deviceName))
            {
                return 1.0 / 60.0;
            }
            try
            {
                ExposeNative.DEVMODE dm = new ExposeNative.DEVMODE();
                dm.dmSize = (short)Marshal.SizeOf(typeof(ExposeNative.DEVMODE));
                if (ExposeNative.EnumDisplaySettings(deviceName, -1, ref dm) && dm.dmDisplayFrequency >= 24 && dm.dmDisplayFrequency <= 500)
                {
                    return 1.0 / dm.dmDisplayFrequency;
                }
            }
            catch
            {
            }
            return 1.0 / 60.0;
        }

        // ---- Critically Damped Spring (adapted from MacDock/Anim.cs, MIT) ----

        private struct Spring1D
        {
            public double Value;
            public double Velocity;

            public Spring1D(double value, double velocity)
            {
                Value = value;
                Velocity = velocity;
            }

            public void Step(double target, double omega, double zeta, double dt)
            {
                if (zeta < 1.0) zeta = 1.0;
                int steps = Math.Max(1, (int)Math.Ceiling(dt / (1.0 / 960.0)));
                double h = dt / steps;
                double k = omega * omega;
                double c = 2.0 * zeta * omega;
                for (int i = 0; i < steps; i++)
                {
                    Velocity += (k * (target - Value) - c * Velocity) * h;
                    Value += Velocity * h;
                }
            }

            public bool IsSettled(double target)
            {
                return Math.Abs(target - Value) < 0.0018 && Math.Abs(Velocity) < 0.025;
            }
        }

        // ---- Window Item & Candidate ----

        private sealed class WindowCandidate
        {
            public IntPtr Handle;
            public uint ProcessId;
            public string Title;
            public string ProcessName;
            public ExposeNative.RECT OuterRect;
            public ExposeNative.RECT FrameRect;
            public ExposeNative.RECT SourceRect;
            public RectangleF FromRect;
            public bool IsBackgroundOnly;
        }

        private sealed class ExposeItem
        {
            public IntPtr Window;
            public IntPtr Thumb;
            public string Title;
            public string ProcessName;
            public ExposeNative.RECT OuterRect;
            public ExposeNative.RECT FrameRect;
            public ExposeNative.RECT Source;
            public ExposeNative.SIZE SourceSize;
            public RectangleF From;
            public RectangleF To;
            public Bitmap Icon;
            public int OriginalZOrder;
            public bool IsBackgroundOnly;
            public volatile bool Dead;
        }

        // ---- Active Overlay Session (HostForm + Owned ChromeForm + DwmFlush Loop) ----

        private sealed class OverlaySession
        {
            private readonly ExposeOverlay _owner;

            internal string OwnerAppTitle
            {
                get { return _owner.AppTitle; }
            }

            private readonly MonitorInfo _monitor;
            private readonly double _dpi;
            private readonly double _displayDt;
            private readonly bool _darkMode;
            private readonly bool _appOnly;
            private readonly string _appName;
            private readonly IntPtr _previousFg;
            private readonly IntPtr _desktopHwnd;
            private Bitmap _blurredBg;

            private readonly object _itemsLock = new object();
            private readonly object _dwmLock = new object();
            private readonly List<ExposeItem> _items = new List<ExposeItem>(); // back to front

            private ExposeHostForm _hostForm;
            private ExposeChromeForm _chromeForm;
            private IntPtr _hostHwnd;
            private IntPtr _chromeHwnd;
            private IntPtr _desktopThumb;
            private ExposeNative.RECT _desktopSource;
            private bool _hasDesktopThumb;
            private IntPtr _taskbarHwnd;
            private IntPtr _taskbarThumb;
            private ExposeNative.RECT _taskbarSource;
            private RectangleF _taskbarFrom;
            private bool _hasTaskbarThumb;
            private bool _initialHasFullscreenCover;
            private int _lastHostAlpha = -1;

            // Feature A (v2.1.4): real composited taskbar Acrylic blur curtain. On
            // Windows 11 DwmRegisterThumbnail on Shell_TrayWnd strips the taskbar's
            // Acrylic blur, so we BitBlt the live composited strip before the host is
            // shown and slide a tiny borderless layered curtain window instead of the
            // blur-less DWM _taskbarThumb.
            private Form _tbCurtainForm;
            private IntPtr _tbCurtainHwnd;
            private IntPtr _tbCurtainDc;
            private IntPtr _tbCurtainBmp;
            private IntPtr _tbCurtainOldBmp;
            private int _tbCurtainW, _tbCurtainH;
            private int _tbCurtainX, _tbCurtainY;
            private int _lastTbAlpha = -1;
            private bool _hasTbCurtain;
            private bool _tbCurtainSuppressed;
            // Smooth off-screen slide of the taskbar (full opacity, real Acrylic blur
            // preserved). Docked edge is resolved once at open: axis is -1/0/+1 per X/Y.
            private int _tbSlideAxisX;
            private int _tbSlideAxisY;
            private int _lastTbOffX = int.MinValue;
            private int _lastTbOffY = int.MinValue;

            // Animation state (shared safely with the DwmFlush worker).
            private readonly object _driveLock = new object();
            private readonly ManualResetEventSlim _animWake = new ManualResetEventSlim(false);
            private Thread _animThread;
            private volatile bool _animActive;
            private volatile bool _stopAnim;
            private volatile bool _driven;
            private volatile bool _initializing;
            private volatile bool _closing;
            private volatile bool _iconsLoaded;
            private volatile bool _wasSettledOpen;
            private int _closingDragEvalFlag;
            private long _settledDriveSeq;
            private long _lastAnimDriveSeq;
            private volatile int _settleSeq;
            private int _lastAnimSettleSeq;
            private double _prog;
            private double _target;
            private double _goal;
            private double _velocity;
            private bool _restoreFocus = true;
            private IntPtr _pickedWindow;
            private volatile bool _hasPickedWindow;
            private volatile int _hoverIndex = -1;
            private long _hoverWindowRaw;
            private volatile bool _hoverClose;
            private double _lastRenderedProg = -999.0;
            private int _lastRenderedHover = -2;
            private bool _lastRenderedHoverClose;
            private bool _lastRenderedIcons;
            private int _lastRenderedCount = -1;
            private string _lastLayoutSummary = string.Empty;
            private string _lastSourceSummary = string.Empty;

            // Cached fonts and brushes for crisp GDI+ chrome rendering.
            private readonly Font _headerFont;
            private readonly Font _headerSubFont;
            private readonly Font _titleFont;

            // Win32 idle safety watchdog.
            private System.Windows.Forms.Timer _watchdog;
            private int _openedTick;

            // Window count snapshot for logging.
            public bool IsAppOnly
            {
                get { return _appOnly; }
            }

            public int ActiveItemCount
            {
                get
                {
                    lock (_itemsLock)
                    {
                        int c = 0;
                        for (int i = 0; i < _items.Count; i++)
                        {
                            if (!_items[i].IsBackgroundOnly && !_items[i].Dead) c++;
                        }
                        return c;
                    }
                }
            }

            public int BackgroundItemCount
            {
                get
                {
                    lock (_itemsLock)
                    {
                        int c = 0;
                        for (int i = 0; i < _items.Count; i++)
                        {
                            if (_items[i].IsBackgroundOnly && !_items[i].Dead) c++;
                        }
                        return c;
                    }
                }
            }

            public bool HasDesktopThumbnail
            {
                get { return _hasDesktopThumb; }
            }

            public bool HasTaskbarThumbnail
            {
                get { return _hasTaskbarThumb; }
            }

            public bool HasBlurredBg
            {
                get { return _blurredBg != null; }
            }

            public string LastLayoutSummary
            {
                get { return _lastLayoutSummary; }
            }

            public string LastSourceSummary
            {
                get { return _lastSourceSummary; }
            }

            public bool Closing
            {
                get { return _closing; }
            }

            public double CurrentProgress
            {
                get { return _prog; }
            }

            public double DriveTarget
            {
                get { return _target; }
            }

            public long SettledDriveSeq
            {
                get { return Interlocked.Read(ref _settledDriveSeq); }
            }

            public OverlaySession(
                ExposeOverlay owner,
                MonitorInfo monitor,
                double dpi,
                double displayDt,
                bool darkMode,
                bool appOnly,
                string appName,
                IntPtr previousFg,
                bool startDriven,
                bool startOpen,
                List<WindowCandidate> candidates,
                IntPtr desktopHwnd,
                Bitmap blurredBg)
            {
                _owner = owner;
                _monitor = monitor;
                _dpi = dpi <= 0 ? 1.0 : dpi;
                _displayDt = displayDt > 0.002 && displayDt < 0.05 ? displayDt : (1.0 / 60.0);
                _darkMode = darkMode;
                _appOnly = appOnly;
                _appName = appName ?? string.Empty;
                _previousFg = previousFg;
                _driven = startDriven;
                _desktopHwnd = desktopHwnd;
                _blurredBg = blurredBg;
                long initSeq = Interlocked.Read(ref owner._driveSeq);
                _settledDriveSeq = initSeq;
                _lastAnimDriveSeq = initSeq;
                _prog = 0.0;
                _target = 0.0;
                _goal = (!startDriven && startOpen) ? 1.0 : 0.0;

                // Reverse EnumWindows (top-to-bottom) to bottom-to-top so DWM stacks accurately.
                if (candidates != null)
                {
                    for (int i = candidates.Count - 1; i >= 0; i--)
                    {
                        WindowCandidate c = candidates[i];
                        if (c == null) continue;
                        ExposeItem it = new ExposeItem();
                        it.Window = c.Handle;
                        it.Title = c.Title ?? string.Empty;
                        it.ProcessName = c.ProcessName ?? "App";
                        it.OuterRect = c.OuterRect;
                        it.FrameRect = c.FrameRect;
                        it.Source = c.SourceRect;
                        it.From = c.FromRect;
                        it.To = c.FromRect;
                        it.IsBackgroundOnly = c.IsBackgroundOnly;
                        _items.Add(it);
                    }
                }

                // Scale point sizes cleanly for Per-Monitor-v2 DPI (WinForms Graphics on DIB uses px).
                _headerFont = CreateBestFont((float)(14.5 * _dpi), FontStyle.Bold);
                _headerSubFont = CreateBestFont((float)(12.5 * _dpi), FontStyle.Regular);
                _titleFont = CreateBestFont((float)(12.0 * _dpi), FontStyle.Regular);
            }

            private static Font CreateBestFont(float pxSize, FontStyle style)
            {
                string[] candidates = new string[] { "Segoe UI Variable Text", "Segoe UI", "Tahoma" };
                for (int i = 0; i < candidates.Length; i++)
                {
                    try
                    {
                        Font f = new Font(candidates[i], pxSize, style, GraphicsUnit.Pixel);
                        if (string.Equals(f.Name, candidates[i], StringComparison.OrdinalIgnoreCase))
                        {
                            return f;
                        }
                        f.Dispose();
                    }
                    catch
                    {
                    }
                }
                return new Font(FontFamily.GenericSansSerif, pxSize, style, GraphicsUnit.Pixel);
            }

            public bool OwnsHandle(IntPtr h)
            {
                return h != IntPtr.Zero && (h == _hostHwnd || h == _chromeHwnd || h == _tbCurtainHwnd);
            }

            public bool InitializeAndShow()
            {
                // WindowScatter trick: height - 1 avoids Windows fullscreen heuristics.
                int overlayH = Math.Max(1, _monitor.Height - 1);

                _hostForm = new ExposeHostForm(this);
                _hostForm.Bounds = new Rectangle(-32000, -32000, _monitor.Width, overlayH);
                _hostHwnd = _hostForm.Handle;

                // Disable Windows 11 rounded corners on the fullscreen overlay host.
                int noRound = ExposeNative.DWMWCP_DONOTROUND;
                ExposeNative.DwmSetWindowAttributeInt(_hostHwnd, ExposeNative.DWMWA_WINDOW_CORNER_PREFERENCE, ref noRound, 4);

                // Start completely transparent until thumbnails are registered off-screen.
                _lastHostAlpha = 0;
                ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, 0, ExposeNative.LWA_ALPHA);

                // 1) Register live desktop thumbnail FIRST so it sits behind all window thumbnails.
                RegisterDesktopThumbnail();

                // 2) Register every window thumbnail FORWARD (bottom-to-top: _items[0] backmost
                //    first, _items[Count-1] frontmost last) so DWM composites the exact real
                //    desktop Z-order. Query DwmQueryThumbnailSourceSize for proportional DPI scaling.
                int validActiveCount = 0;
                bool hasFullscreenCover = false;
                StringBuilder zLog = new StringBuilder();
                lock (_itemsLock)
                {
                    List<ExposeItem> registered = new List<ExposeItem>(_items.Count);
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        IntPtr thumb;
                        if (ExposeNative.DwmRegisterThumbnail(_hostHwnd, it.Window, out thumb) == 0 && thumb != IntPtr.Zero)
                        {
                            it.Thumb = thumb;
                            ExposeNative.SIZE srcSize;
                            ExposeNative.RECT scaledSrc;
                            RectangleF scaledFrom;
                            ComputeScaledSourceAndFromRect(
                                thumb,
                                it.Window,
                                it.OuterRect,
                                it.FrameRect,
                                _monitor,
                                _dpi,
                                out srcSize,
                                out scaledSrc,
                                out scaledFrom);
                            it.SourceSize = srcSize;
                            it.Source = scaledSrc;
                            it.From = scaledFrom;
                            if (it.IsBackgroundOnly)
                            {
                                it.To = scaledFrom;
                            }

                            it.OriginalZOrder = registered.Count;
                            registered.Add(it);
                            if (!it.IsBackgroundOnly)
                            {
                                validActiveCount++;
                            }

                            if (zLog.Length > 0) zLog.Append(" | ");
                            string sn = it.ProcessName ?? "App";
                            if (sn.Length > 14) sn = sn.Substring(0, 14);
                            zLog.Append(string.Format(
                                "[{0}:{1}{2}] outer=({3},{4},{5},{6}) frame=({7},{8},{9},{10}) srcSz={11}x{12} src=({13},{14},{15},{16})",
                                registered.Count - 1,
                                sn,
                                it.IsBackgroundOnly ? ":bg" : string.Empty,
                                it.OuterRect.Left,
                                it.OuterRect.Top,
                                it.OuterRect.Right,
                                it.OuterRect.Bottom,
                                it.FrameRect.Left,
                                it.FrameRect.Top,
                                it.FrameRect.Right,
                                it.FrameRect.Bottom,
                                it.SourceSize.cx,
                                it.SourceSize.cy,
                                it.Source.Left,
                                it.Source.Top,
                                it.Source.Right,
                                it.Source.Bottom));
                        }
                    }
                    _items.Clear();
                    _items.AddRange(registered);

                    // Suppress the taskbar only when the topmost window covering this monitor
                    // is fullscreen, so background fullscreen windows behind normal windows
                    // still show the taskbar just like the real desktop.
                    if (registered.Count > 0)
                    {
                        ExposeItem topItem = registered[registered.Count - 1];
                        if (IsFullscreenCover(topItem.FrameRect, _monitor))
                        {
                            hasFullscreenCover = true;
                        }
                    }
                }

                if (validActiveCount == 0)
                {
                    return false;
                }

                _initialHasFullscreenCover = hasFullscreenCover;

                // 2b) Capture the composited taskbar strip into an owned curtain window FIRST so the
                //     Acrylic blur is preserved. Only register the DWM taskbar thumbnail as a fallback
                //     when the curtain capture did not succeed, so _taskbarThumb is never orphaned on
                //     top at opacity 255 behind the curtain.
                TryCaptureTaskbarCurtain(!hasFullscreenCover);
                if (!hasFullscreenCover && !_hasTbCurtain)
                {
                    lock (_dwmLock)
                    {
                        RegisterTaskbarThumbnailLocked();
                    }
                }

                _lastSourceSummary = string.Format(
                    "ExposeZOrder(b->t): {0} | taskbar={1} fsCover={2}",
                    zLog.ToString(),
                    _hasTaskbarThumb ? string.Format("({0:F0},{1:F0} {2:F0}x{3:F0})", _taskbarFrom.X, _taskbarFrom.Y, _taskbarFrom.Width, _taskbarFrom.Height) : "none",
                    hasFullscreenCover);

                // 3) Compute balanced, aspect-preserving Expose grid layout (active items only).
                ComputeLayout();

                // 4) Position thumbnails at progress = 0.0 (their exact real desktop positions).
                ApplyDwmFrame(0.0);

                // 5) Show host off-screen -> move into exact monitor rect -> focus.
                // Guard OnHostDeactivate during initial Show/SetWindowPos/Activate
                // so a transient deactivation while creating _chromeForm cannot call
                // FinishClose() and null _hostForm mid-initialization!
                _initializing = true;
                _openedTick = Environment.TickCount;
                try
                {
                    _hostForm.Show();
                    ExposeNative.SetWindowPos(
                        _hostHwnd,
                        ExposeNative.HWND_TOPMOST,
                        _monitor.Left,
                        _monitor.Top,
                        _monitor.Width,
                        overlayH,
                        ExposeNative.SWP_SHOWWINDOW);
                    // Re-apply once more to defeat any mixed-DPI resize adjustment.
                    ExposeNative.SetWindowPos(
                        _hostHwnd,
                        ExposeNative.HWND_TOPMOST,
                        _monitor.Left,
                        _monitor.Top,
                        _monitor.Width,
                        overlayH,
                        ExposeNative.SWP_NOMOVE | ExposeNative.SWP_NOSIZE);

                    // Keep host opaque (255) from the start when _hasDesktopThumb is true because
                    // at p = 0.0 the DWM thumbnails match the real desktop pixel-for-pixel (0 px
                    // shift), eliminating moving-window alpha ghosting during open/close.
                    _lastHostAlpha = _hasDesktopThumb ? 255 : 0;
                    ExposeNative.SetLayeredWindowAttributes(
                        _hostHwnd,
                        0,
                        (byte)_lastHostAlpha,
                        ExposeNative.LWA_ALPHA);

                    // 6) Create owned click-through ChromeForm right above host thumbnails.
                    _chromeForm = new ExposeChromeForm(_monitor.Left, _monitor.Top, _monitor.Width, overlayH, _owner.AppTitle);
                    _chromeHwnd = _chromeForm.Handle;
                    _chromeForm.Show(_hostForm);
                    ExposeNative.SetWindowPos(
                        _chromeHwnd,
                        ExposeNative.HWND_TOPMOST,
                        _monitor.Left,
                        _monitor.Top,
                        _monitor.Width,
                        overlayH,
                        ExposeNative.SWP_NOACTIVATE | ExposeNative.SWP_SHOWWINDOW);

                    // Activate host with ForceForeground so the background tray process
                    // defeats Windows' foreground lock and Esc / Enter / Deactivate work reliably (P1-7).
                    _openedTick = Environment.TickCount;
                    ForceForeground(_hostHwnd, false);
                    if (_hostForm != null && !_hostForm.IsDisposed)
                    {
                        _hostForm.Activate();
                    }

                    // Enforce strict Z-order after activation: ChromeForm > TbCurtainForm > HostForm.
                    // Raise the taskbar curtain to topmost at its exact captured screen bounds
                    // (pixel-exact across mixed-DPI monitors), then re-assert the chrome strictly
                    // above it so the curtain never occludes chrome and never sinks behind the host.
                    if (_hasTbCurtain && _tbCurtainHwnd != IntPtr.Zero)
                    {
                        ExposeNative.SetWindowPos(
                            _tbCurtainHwnd,
                            ExposeNative.HWND_TOPMOST,
                            _tbCurtainX,
                            _tbCurtainY,
                            _tbCurtainW,
                            _tbCurtainH,
                            ExposeNative.SWP_NOACTIVATE | ExposeNative.SWP_SHOWWINDOW);
                        if (_chromeHwnd != IntPtr.Zero)
                        {
                            ExposeNative.SetWindowPos(
                                _chromeHwnd,
                                ExposeNative.HWND_TOPMOST,
                                0, 0, 0, 0,
                                ExposeNative.SWP_NOACTIVATE | ExposeNative.SWP_NOMOVE | ExposeNative.SWP_NOSIZE);
                        }
                    }
                }
                finally
                {
                    _initializing = false;
                }
                if (_closing || _hostForm == null)
                {
                    return false;
                }

                // Start DwmFlush-paced animation thread.
                _stopAnim = false;
                lock (_driveLock)
                {
                    _animActive = true;
                }
                _animThread = new Thread(AnimLoop);
                _animThread.IsBackground = true;
                _animThread.Name = _owner.AppTitle + "ExposeAnim";
                _animThread.Priority = ThreadPriority.AboveNormal;
                _animThread.Start();

                // Start 1.5s drag-safety watchdog (borrowed from MacDock/GestureOverview.cs).
                _watchdog = new System.Windows.Forms.Timer();
                _watchdog.Interval = 400;
                _watchdog.Tick += OnWatchdogTick;
                _watchdog.Start();

                // Load real app icons on a background thread so opening never stalls.
                Thread iconThread = new Thread(LoadIconsBackground);
                iconThread.IsBackground = true;
                iconThread.Name = _owner.AppTitle + "ExposeIcons";
                iconThread.Start();

                RenderChromeIfNeeded(true);
                return true;
            }

            private static bool IsFullscreenCover(ExposeNative.RECT frameRect, MonitorInfo monitor)
            {
                return frameRect.Left <= monitor.Left + 2
                    && frameRect.Top <= monitor.Top + 2
                    && frameRect.Right >= monitor.Right - 2
                    && frameRect.Bottom >= monitor.Bottom - 2;
            }

            private static void ClampSourceRect(ref int srcL, ref int srcT, ref int srcR, ref int srcB, int maxW, int maxH)
            {
                if (maxW < 1) maxW = 1;
                if (maxH < 1) maxH = 1;
                if (srcL < 0) srcL = 0;
                if (srcT < 0) srcT = 0;
                if (srcL >= maxW) srcL = maxW - 1;
                if (srcT >= maxH) srcT = maxH - 1;
                if (srcR > maxW) srcR = maxW;
                if (srcB > maxH) srcB = maxH;
                if (srcR <= srcL) srcR = Math.Min(maxW, srcL + 1);
                if (srcB <= srcT) srcB = Math.Min(maxH, srcT + 1);
            }

            // Pure helper: on Windows 11, DwmUpdateThumbnailProperties with fSourceClientAreaOnly=false
            // anchors rcSource=(0,0) at outerRect.TopLeft (GetWindowRect), even though
            // DwmQueryThumbnailSourceSize returns the extended-frame (visW x visH) dimensions.
            // Shifting rcSource by (padL, padT) without clamping Right/Bottom to srcSize aligns
            // thumbnails 1:1 with zero shift, zero edge clipping, and zero card overhang.
            internal static ExposeNative.RECT ComputeThumbnailSourceRect(
                ExposeNative.RECT outerRect,
                int visL,
                int visT,
                int visR,
                int visB,
                ExposeNative.SIZE srcSize,
                bool useOuterCrop)
            {
                int outerW = Math.Max(1, outerRect.Right - outerRect.Left);
                int outerH = Math.Max(1, outerRect.Bottom - outerRect.Top);
                int visW = Math.Max(1, visR - visL);
                int visH = Math.Max(1, visB - visT);

                if (!useOuterCrop)
                {
                    int padL = Math.Max(0, visL - outerRect.Left);
                    int padT = Math.Max(0, visT - outerRect.Top);
                    double sx = (double)srcSize.cx / visW;
                    double sy = (double)srcSize.cy / visH;
                    int srcL = (int)Math.Round(padL * sx);
                    int srcT = (int)Math.Round(padT * sy);
                    return new ExposeNative.RECT
                    {
                        Left = srcL,
                        Top = srcT,
                        Right = srcL + srcSize.cx,
                        Bottom = srcT + srcSize.cy
                    };
                }
                else
                {
                    double sx = (double)srcSize.cx / outerW;
                    double sy = (double)srcSize.cy / outerH;
                    int srcL = (int)Math.Round((visL - outerRect.Left) * sx);
                    int srcT = (int)Math.Round((visT - outerRect.Top) * sy);
                    int srcR = (int)Math.Round((visR - outerRect.Left) * sx);
                    int srcB = (int)Math.Round((visB - outerRect.Top) * sy);
                    ClampSourceRect(ref srcL, ref srcT, ref srcR, ref srcB, srcSize.cx, srcSize.cy);
                    return new ExposeNative.RECT
                    {
                        Left = srcL,
                        Top = srcT,
                        Right = srcR,
                        Bottom = srcB
                    };
                }
            }

            private static void ComputeScaledSourceAndFromRect(
                IntPtr thumb,
                IntPtr hwnd,
                ExposeNative.RECT outerRect,
                ExposeNative.RECT frameRect,
                MonitorInfo monitor,
                double monitorDpiScale,
                out ExposeNative.SIZE srcSize,
                out ExposeNative.RECT sourceRect,
                out RectangleF fromRect)
            {
                int visL = Math.Max(frameRect.Left, outerRect.Left);
                int visT = Math.Max(frameRect.Top, outerRect.Top);
                int visR = Math.Min(frameRect.Right, outerRect.Right);
                int visB = Math.Min(frameRect.Bottom, outerRect.Bottom);
                if (visR <= visL || visB <= visT)
                {
                    visL = frameRect.Left;
                    visT = frameRect.Top;
                    visR = frameRect.Right;
                    visB = frameRect.Bottom;
                }

                fromRect = new RectangleF(
                    visL - monitor.Left,
                    visT - monitor.Top,
                    Math.Max(1, visR - visL),
                    Math.Max(1, visB - visT));

                srcSize = new ExposeNative.SIZE();
                if (ExposeNative.DwmQueryThumbnailSourceSize(thumb, out srcSize) == 0 && srcSize.cx > 0 && srcSize.cy > 0)
                {
                    int outerW = Math.Max(1, outerRect.Right - outerRect.Left);
                    int outerH = Math.Max(1, outerRect.Bottom - outerRect.Top);
                    int visW = Math.Max(1, visR - visL);
                    int visH = Math.Max(1, visB - visT);
                    bool hasInvisibleBorder = (visL > outerRect.Left || visT > outerRect.Top || visR < outerRect.Right || visB < outerRect.Bottom);

                    bool matchesFrameExact = Math.Abs(srcSize.cx - visW) <= 2 && Math.Abs(srcSize.cy - visH) <= 2;
                    bool matchesOuterExact = hasInvisibleBorder && Math.Abs(srcSize.cx - outerW) <= 2 && Math.Abs(srcSize.cy - outerH) <= 2;

                    // On Windows 11, DwmQueryThumbnailSourceSize returns the extended-frame bitmap
                    // (without invisible resize shadow borders) even for DPI-virtualized windows.
                    // Prefer GetDpiForWindow-scaled pixel comparison over aspect-ratio alone so
                    // ~2:1 (3-sided border) and ~1:1 (4-sided border) windows are never ambiguous.
                    bool useOuterCrop = false;
                    if (matchesOuterExact)
                    {
                        useOuterCrop = true;
                    }
                    else if (!matchesFrameExact && hasInvisibleBorder)
                    {
                        bool decidedByDpi = false;
                        if (hwnd != IntPtr.Zero && monitorDpiScale > 0.5)
                        {
                            uint winDpi = 0;
                            try { winDpi = ExposeNative.GetDpiForWindow(hwnd); } catch { winDpi = 0; }
                            double monDpi = monitorDpiScale * 96.0;
                            if (winDpi >= 72 && winDpi <= 480 && monDpi >= 72.0 && monDpi <= 480.0)
                            {
                                double dpiRatio = (double)winDpi / monDpi;
                                double expVisW = visW * dpiRatio;
                                double expVisH = visH * dpiRatio;
                                double expOuterW = outerW * dpiRatio;
                                double expOuterH = outerH * dpiRatio;
                                double distFrame = Math.Abs(srcSize.cx - expVisW) + Math.Abs(srcSize.cy - expVisH);
                                double distOuter = Math.Abs(srcSize.cx - expOuterW) + Math.Abs(srcSize.cy - expOuterH);
                                double tol = Math.Max(8.0, Math.Max(srcSize.cx, srcSize.cy) * 0.05);
                                if (Math.Min(distFrame, distOuter) <= tol)
                                {
                                    useOuterCrop = (distOuter + 0.5 < distFrame);
                                    decidedByDpi = true;
                                }
                            }
                        }

                        if (!decidedByDpi)
                        {
                            double relOuterDiff = Math.Abs((double)srcSize.cx / outerW - (double)srcSize.cy / outerH);
                            double relFrameDiff = Math.Abs((double)srcSize.cx / visW - (double)srcSize.cy / visH);
                            useOuterCrop = (relOuterDiff + 0.0005 < relFrameDiff);
                        }
                    }

                    sourceRect = ComputeThumbnailSourceRect(
                        outerRect,
                        visL,
                        visT,
                        visR,
                        visB,
                        srcSize,
                        useOuterCrop);
                }
                else
                {
                    int relL = Math.Max(0, visL - outerRect.Left);
                    int relT = Math.Max(0, visT - outerRect.Top);
                    sourceRect = new ExposeNative.RECT
                    {
                        Left = relL,
                        Top = relT,
                        Right = relL + Math.Max(1, visR - visL),
                        Bottom = relT + Math.Max(1, visB - visT)
                    };
                }
            }

            private void RegisterDesktopThumbnail()
            {
                if (_desktopHwnd == IntPtr.Zero || !ExposeNative.IsWindow(_desktopHwnd))
                {
                    return;
                }

                IntPtr thumb;
                if (ExposeNative.DwmRegisterThumbnail(_hostHwnd, _desktopHwnd, out thumb) != 0 || thumb == IntPtr.Zero)
                {
                    return;
                }

                ExposeNative.SIZE sz;
                if (ExposeNative.DwmQueryThumbnailSourceSize(thumb, out sz) != 0 || sz.cx <= 0 || sz.cy <= 0)
                {
                    ExposeNative.DwmUnregisterThumbnail(thumb);
                    return;
                }

                // Source coordinates are relative to the virtual-screen-spanning desktop window,
                // proportionally scaled and clamped to DwmQueryThumbnailSourceSize.
                // Crop the bottom 1 px to match overlayH (_monitor.Height - 1) 1:1 with zero vertical squash.
                int overlayH = Math.Max(1, _monitor.Height - 1);
                ExposeNative.RECT deskRect;
                if (ExposeNative.GetWindowRect(_desktopHwnd, out deskRect))
                {
                    int deskW = Math.Max(1, deskRect.Right - deskRect.Left);
                    int deskH = Math.Max(1, deskRect.Bottom - deskRect.Top);
                    double sx = (double)sz.cx / deskW;
                    double sy = (double)sz.cy / deskH;
                    int srcL = (int)Math.Round((_monitor.Left - deskRect.Left) * sx);
                    int srcT = (int)Math.Round((_monitor.Top - deskRect.Top) * sy);
                    int srcR = (int)Math.Round((_monitor.Right - deskRect.Left) * sx);
                    int srcB = (int)Math.Round((_monitor.Top + overlayH - deskRect.Top) * sy);
                    ClampSourceRect(ref srcL, ref srcT, ref srcR, ref srcB, sz.cx, sz.cy);
                    _desktopSource = new ExposeNative.RECT
                    {
                        Left = srcL,
                        Top = srcT,
                        Right = srcR,
                        Bottom = srcB
                    };
                }
                else
                {
                    _desktopSource = new ExposeNative.RECT
                    {
                        Left = 0,
                        Top = 0,
                        Right = sz.cx,
                        Bottom = Math.Max(1, sz.cy - 1)
                    };
                }

                _desktopThumb = thumb;
                _hasDesktopThumb = true;
            }

            private IntPtr FindTaskbarForMonitor()
            {
                // Check Shell_TrayWnd unconditionally in case the primary taskbar was moved
                // onto a non-primary monitor.
                IntPtr primaryTray = ExposeNative.FindWindow("Shell_TrayWnd", null);
                if (primaryTray != IntPtr.Zero && ExposeNative.IsWindow(primaryTray) && ExposeNative.IsWindowVisible(primaryTray))
                {
                    ExposeNative.RECT tr;
                    if (ExposeNative.GetWindowRect(primaryTray, out tr))
                    {
                        int il = Math.Max(tr.Left, _monitor.Left);
                        int it = Math.Max(tr.Top, _monitor.Top);
                        int ir = Math.Min(tr.Right, _monitor.Right);
                        int ib = Math.Min(tr.Bottom, _monitor.Bottom);
                        if (ir > il && ib > it)
                        {
                            return primaryTray;
                        }
                    }
                }

                IntPtr found = IntPtr.Zero;
                ExposeNative.EnumWindows(delegate(IntPtr h, IntPtr lParam)
                {
                    if (!ExposeNative.IsWindowVisible(h)) return true;
                    string cls = GetWindowClass(h);
                    if (!string.Equals(cls, "Shell_SecondaryTrayWnd", StringComparison.Ordinal)) return true;
                    ExposeNative.RECT tr;
                    if (!ExposeNative.GetWindowRect(h, out tr)) return true;
                    int il = Math.Max(tr.Left, _monitor.Left);
                    int it = Math.Max(tr.Top, _monitor.Top);
                    int ir = Math.Min(tr.Right, _monitor.Right);
                    int ib = Math.Min(tr.Bottom, _monitor.Bottom);
                    if (ir > il && ib > it)
                    {
                        found = h;
                        return false;
                    }
                    return true;
                }, IntPtr.Zero);

                return found;
            }

            // Feature A: BitBlt the live composited taskbar strip into an offscreen DC/bitmap
            // and raise a tiny borderless layered curtain window over it. Called BEFORE the
            // host is shown so the real Acrylic blur is captured intact.
            private void TryCaptureTaskbarCurtain(bool allowCurtain)
            {
                if (!allowCurtain)
                {
                    return;
                }

                IntPtr tbHwnd = FindTaskbarForMonitor();
                if (tbHwnd == IntPtr.Zero)
                {
                    return;
                }

                ExposeNative.RECT tr;
                if (!ExposeNative.GetWindowRect(tbHwnd, out tr))
                {
                    return;
                }

                // Intersect the taskbar rect with this monitor's bounds -> screen rect.
                int tbScreenL = Math.Max(tr.Left, _monitor.Left);
                int tbScreenT = Math.Max(tr.Top, _monitor.Top);
                int tbScreenR = Math.Min(tr.Right, _monitor.Right);
                int tbScreenB = Math.Min(tr.Bottom, _monitor.Bottom);
                int tbW = tbScreenR - tbScreenL;
                int tbH = tbScreenB - tbScreenT;
                if (tbW <= 0 || tbH <= 0)
                {
                    return;
                }
                // Clamp height so the curtain never trips Windows fullscreen heuristics.
                int maxH = Math.Max(1, _monitor.Height - 1);
                if (tbH > maxH)
                {
                    tbH = maxH;
                }

                IntPtr screenDc = ExposeNative.GetDC(IntPtr.Zero);
                if (screenDc == IntPtr.Zero)
                {
                    return;
                }

                IntPtr memDc = IntPtr.Zero;
                IntPtr memBmp = IntPtr.Zero;
                IntPtr oldBmp = IntPtr.Zero;
                bool ok = false;
                try
                {
                    memDc = ExposeNative.CreateCompatibleDC(screenDc);
                    if (memDc == IntPtr.Zero)
                    {
                        return;
                    }
                    memBmp = ExposeNative.CreateCompatibleBitmap(screenDc, tbW, tbH);
                    if (memBmp == IntPtr.Zero)
                    {
                        return;
                    }
                    oldBmp = ExposeNative.SelectObject(memDc, memBmp);
                    if (oldBmp == IntPtr.Zero)
                    {
                        return;
                    }
                    // CAPTUREBLT grabs the layered/composited Acrylic pixels exactly as shown.
                    if (!ExposeNative.BitBlt(
                        memDc, 0, 0, tbW, tbH,
                        screenDc, tbScreenL, tbScreenT,
                        ExposeNative.SRCCOPY | ExposeNative.CAPTUREBLT))
                    {
                        return;
                    }
                    ok = true;
                }
                finally
                {
                    ExposeNative.ReleaseDC(IntPtr.Zero, screenDc);
                    if (!ok)
                    {
                        if (oldBmp != IntPtr.Zero && memDc != IntPtr.Zero)
                        {
                            try { ExposeNative.SelectObject(memDc, oldBmp); } catch { }
                        }
                        if (memBmp != IntPtr.Zero)
                        {
                            try { ExposeNative.DeleteObject(memBmp); } catch { }
                        }
                        if (memDc != IntPtr.Zero)
                        {
                            try { ExposeNative.DeleteDC(memDc); } catch { }
                        }
                    }
                }

                _tbCurtainDc = memDc;
                _tbCurtainBmp = memBmp;
                _tbCurtainOldBmp = oldBmp;
                _tbCurtainW = tbW;
                _tbCurtainH = tbH;
                _tbCurtainX = tbScreenL;
                _tbCurtainY = tbScreenT;

                // Resolve the docked edge once so the curtain slides straight off that
                // edge (down/up/left/right) instead of fading. Compare the taskbar
                // strip against the monitor rect: the edge it hugs is the slide-out
                // direction. Bottom is the Win11 default.
                _tbSlideAxisX = 0;
                _tbSlideAxisY = 0;
                int tbDistLeft = tbScreenL - _monitor.Left;
                int tbDistTop = tbScreenT - _monitor.Top;
                int tbDistRight = _monitor.Right - (tbScreenL + tbW);
                int tbDistBottom = _monitor.Bottom - (tbScreenT + tbH);
                if (tbW >= tbH)
                {
                    // Horizontal strip: docked on the top or bottom edge.
                    if (tbDistTop < tbDistBottom)
                    {
                        _tbSlideAxisY = -1;
                    }
                    else
                    {
                        _tbSlideAxisY = 1;
                    }
                }
                else
                {
                    // Vertical strip: docked on the left or right edge.
                    if (tbDistLeft <= tbDistRight)
                    {
                        _tbSlideAxisX = -1;
                    }
                    else
                    {
                        _tbSlideAxisX = 1;
                    }
                }
                // Frame 0 starts at rest, exactly over the real taskbar, zero jump.
                _lastTbOffX = 0;
                _lastTbOffY = 0;

                try
                {
                    _tbCurtainForm = new TbCurtainForm(this, tbW, tbH);
                    _tbCurtainForm.StartPosition = FormStartPosition.Manual;
                    _tbCurtainForm.ShowInTaskbar = false;
                    _tbCurtainForm.Bounds = new Rectangle(tbScreenL, tbScreenT, tbW, tbH);
                    _tbCurtainHwnd = _tbCurtainForm.Handle;

                    ExposeNative.SetLayeredWindowAttributes(_tbCurtainHwnd, 0, 255, ExposeNative.LWA_ALPHA);
                    ExposeNative.ShowWindow(_tbCurtainHwnd, ExposeNative.SW_SHOWNOACTIVATE);
                    _hasTbCurtain = true;
                    _lastTbAlpha = 255;
                }
                catch (Exception ex)
                {
                    _owner.Log("ExposeOverlay: TryCaptureTaskbarCurtain show failed, falling back to thumbnail: " + ex.Message);
                    if (_tbCurtainForm != null)
                    {
                        try { _tbCurtainForm.Dispose(); } catch { }
                        _tbCurtainForm = null;
                    }
                    if (_tbCurtainDc != IntPtr.Zero)
                    {
                        if (_tbCurtainOldBmp != IntPtr.Zero)
                        {
                            try { ExposeNative.SelectObject(_tbCurtainDc, _tbCurtainOldBmp); } catch { }
                            _tbCurtainOldBmp = IntPtr.Zero;
                        }
                        if (_tbCurtainBmp != IntPtr.Zero)
                        {
                            try { ExposeNative.DeleteObject(_tbCurtainBmp); } catch { }
                            _tbCurtainBmp = IntPtr.Zero;
                        }
                        try { ExposeNative.DeleteDC(_tbCurtainDc); } catch { }
                        _tbCurtainDc = IntPtr.Zero;
                    }
                    _tbCurtainHwnd = IntPtr.Zero;
                    _tbCurtainW = 0;
                    _tbCurtainH = 0;
                    _tbCurtainX = 0;
                    _tbCurtainY = 0;
                    _hasTbCurtain = false;
                }
            }

            // Paints the captured taskbar strip 1:1 with zero flicker (double-buffered form).
            internal void PaintTbCurtain(IntPtr destDc)
            {
                if (_tbCurtainDc == IntPtr.Zero || destDc == IntPtr.Zero)
                {
                    return;
                }
                ExposeNative.BitBlt(
                    destDc, 0, 0, _tbCurtainW, _tbCurtainH,
                    _tbCurtainDc, 0, 0, ExposeNative.SRCCOPY);
            }

            private bool RegisterTaskbarThumbnailLocked()
            {
                IntPtr taskbarHwnd = _taskbarHwnd;
                if (taskbarHwnd == IntPtr.Zero
                    || !ExposeNative.IsWindow(taskbarHwnd)
                    || !ExposeNative.IsWindowVisible(taskbarHwnd))
                {
                    taskbarHwnd = FindTaskbarForMonitor();
                }
                if (taskbarHwnd == IntPtr.Zero)
                {
                    _taskbarHwnd = IntPtr.Zero;
                    _taskbarThumb = IntPtr.Zero;
                    _hasTaskbarThumb = false;
                    return false;
                }

                ExposeNative.RECT outerRect;
                if (!ExposeNative.GetWindowRect(taskbarHwnd, out outerRect))
                {
                    return false;
                }
                ExposeNative.RECT frameRect;
                if (ExposeNative.DwmGetWindowAttributeRect(taskbarHwnd, ExposeNative.DWMWA_EXTENDED_FRAME_BOUNDS, out frameRect, Marshal.SizeOf(typeof(ExposeNative.RECT))) != 0)
                {
                    frameRect = outerRect;
                }

                int il = Math.Max(frameRect.Left, _monitor.Left);
                int it = Math.Max(frameRect.Top, _monitor.Top);
                int ir = Math.Min(frameRect.Right, _monitor.Right);
                int ib = Math.Min(frameRect.Bottom, _monitor.Bottom);
                if (ir <= il || ib <= it)
                {
                    return false;
                }

                IntPtr thumb;
                int hr = ExposeNative.DwmRegisterThumbnail(_hostHwnd, taskbarHwnd, out thumb);
                if (hr != 0 || thumb == IntPtr.Zero)
                {
                    _owner.Log(string.Format("ExposeOverlay: taskbar DwmRegisterThumbnail failed hr=0x{0:X8}", hr));
                    return false;
                }

                ExposeNative.SIZE tbSize;
                ExposeNative.RECT tbSource;
                RectangleF tbFrom;
                ComputeScaledSourceAndFromRect(thumb, taskbarHwnd, outerRect, frameRect, _monitor, _dpi, out tbSize, out tbSource, out tbFrom);
                if (tbSize.cx <= 0 || tbSize.cy <= 0)
                {
                    try { ExposeNative.DwmUnregisterThumbnail(thumb); } catch { }
                    return false;
                }

                _taskbarHwnd = taskbarHwnd;
                _taskbarThumb = thumb;
                _taskbarSource = tbSource;
                _taskbarFrom = tbFrom;
                _hasTaskbarThumb = true;

                // Resolve the docked edge for the fallback thumbnail slide (same scheme as
                // the curtain path) so it glides off its edge at full opacity, not fades.
                _tbSlideAxisX = 0;
                _tbSlideAxisY = 0;
                float tbMonL = _taskbarFrom.Left;
                float tbMonT = _taskbarFrom.Top;
                float tbMonR = (_monitor.Width) - _taskbarFrom.Right;
                float tbMonB = (_monitor.Height - 1) - _taskbarFrom.Bottom;
                if (_taskbarFrom.Width >= _taskbarFrom.Height)
                {
                    if (tbMonT <= tbMonB)
                    {
                        _tbSlideAxisY = -1;
                    }
                    else
                    {
                        _tbSlideAxisY = 1;
                    }
                }
                else
                {
                    if (tbMonL <= tbMonR)
                    {
                        _tbSlideAxisX = -1;
                    }
                    else
                    {
                        _tbSlideAxisX = 1;
                    }
                }
                _lastTbOffX = 0;
                _lastTbOffY = 0;
                return true;
            }

            // Caller MUST hold _dwmLock (and must NOT hold _itemsLock or _driveLock).
            private void RebuildThumbnailZOrderLocked(
                bool suppressTaskbarForFullscreen,
                out string taskbarAction,
                out int registeredCount,
                out int failedCount,
                out List<string> failLogs)
            {
                taskbarAction = "none";
                registeredCount = 0;
                failedCount = 0;
                failLogs = null;
                if (_closing || _hostHwnd == IntPtr.Zero) return;

                // 1) Unregister taskbar thumbnail first so zero stale handles survive.
                IntPtr oldTb = _taskbarThumb;
                _taskbarThumb = IntPtr.Zero;
                _hasTaskbarThumb = false;
                if (oldTb != IntPtr.Zero)
                {
                    try { ExposeNative.DwmUnregisterThumbnail(oldTb); } catch { }
                }

                // 2) Unregister ALL window thumbnails (leaving _desktopThumb at slot 0),
                //    then re-register every live window in strict bottom-to-top _items order
                //    so DWM has zero duplicate (dest, src) pairs and zero slot reuse behind
                //    higher-Z windows.
                lock (_itemsLock)
                {
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (it.Thumb != IntPtr.Zero)
                        {
                            IntPtr oldThumb = it.Thumb;
                            it.Thumb = IntPtr.Zero;
                            try { ExposeNative.DwmUnregisterThumbnail(oldThumb); } catch { }
                        }
                    }

                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (it.Dead) continue;
                        if (!ExposeNative.IsWindow(it.Window))
                        {
                            it.Dead = true;
                            continue;
                        }
                        IntPtr fresh;
                        int hr = ExposeNative.DwmRegisterThumbnail(_hostHwnd, it.Window, out fresh);
                        if (hr == 0 && fresh != IntPtr.Zero)
                        {
                            it.Thumb = fresh;
                            registeredCount++;
                        }
                        else
                        {
                            failedCount++;
                            if (failLogs == null) failLogs = new List<string>();
                            failLogs.Add(string.Format("hwnd=0x{0:X}({1}) hr=0x{2:X8}", it.Window.ToInt64(), it.ProcessName ?? "App", hr));
                        }
                    }
                }

                // 3) Re-register taskbar thumbnail LAST (above all windows) unless suppressed for fullscreen.
                if (_hasTbCurtain)
                {
                    // Feature A: the blurred curtain owns the taskbar region. Never register the
                    // blur-less DWM _taskbarThumb (it would replace the real Acrylic blur).
                    _tbCurtainSuppressed = suppressTaskbarForFullscreen;
                    if (_tbCurtainSuppressed
                        && _tbCurtainHwnd != IntPtr.Zero
                        && _lastTbAlpha != 0)
                    {
                        ExposeNative.SetLayeredWindowAttributes(_tbCurtainHwnd, 0, 0, ExposeNative.LWA_ALPHA);
                        _lastTbAlpha = 0;
                    }
                    taskbarAction = suppressTaskbarForFullscreen ? "curtain-suppressed-fullscreen" : "curtain";
                }
                else if (suppressTaskbarForFullscreen)
                {
                    taskbarAction = "unregistered-fullscreen";
                }
                else
                {
                    if (RegisterTaskbarThumbnailLocked())
                    {
                        taskbarAction = "reregistered-above";
                    }
                    else
                    {
                        taskbarAction = "none";
                    }
                }

                // 4) Commit updated properties in bottom-to-top order before releasing _dwmLock.
                ApplyDwmFrameLocked(_prog);
            }

            private IntPtr GetHoverWindow()
            {
                return new IntPtr(Interlocked.Read(ref _hoverWindowRaw));
            }

            private void SetHoverWindow(IntPtr hwnd)
            {
                Interlocked.Exchange(ref _hoverWindowRaw, hwnd.ToInt64());
            }

            private void ClearHoverState()
            {
                _hoverIndex = -1;
                SetHoverWindow(IntPtr.Zero);
                _hoverClose = false;
            }

            private bool IsClosingWithPick()
            {
                if (!_hasPickedWindow) return false;
                lock (_driveLock)
                {
                    return !_driven && _goal <= 0.0;
                }
            }

            private static int CompareByOriginalZOrder(ExposeItem a, ExposeItem b)
            {
                if (a == null && b == null) return 0;
                if (a == null) return -1;
                if (b == null) return 1;
                return a.OriginalZOrder.CompareTo(b.OriginalZOrder);
            }

            private bool PromoteWindowToForefront(IntPtr hwnd, string source)
            {
                if (_closing || hwnd == IntPtr.Zero) return false;

                string procName = "App";
                bool pickedIsFullscreen = false;
                string taskbarAction = "none";
                int regCount = 0;
                int failCount = 0;
                bool promoted = false;
                List<string> failLogs = null;

                lock (_dwmLock)
                {
                    if (_closing || _hostHwnd == IntPtr.Zero) return false;

                    ExposeItem chosen = null;
                    lock (_itemsLock)
                    {
                        int foundIdx = -1;
                        for (int i = 0; i < _items.Count; i++)
                        {
                            ExposeItem it = _items[i];
                            if (!it.Dead && !it.IsBackgroundOnly && it.Window == hwnd)
                            {
                                foundIdx = i;
                                chosen = it;
                                break;
                            }
                        }
                        if (foundIdx < 0 || chosen == null)
                        {
                            return false;
                        }
                        if (foundIdx != _items.Count - 1)
                        {
                            _items.RemoveAt(foundIdx);
                            _items.Add(chosen);
                        }
                        procName = chosen.ProcessName ?? "App";
                        pickedIsFullscreen = IsFullscreenCover(chosen.FrameRect, _monitor);
                    }

                    _pickedWindow = chosen.Window;
                    _hasPickedWindow = true;

                    RebuildThumbnailZOrderLocked(
                        pickedIsFullscreen,
                        out taskbarAction,
                        out regCount,
                        out failCount,
                        out failLogs);
                    promoted = true;
                }

                if (promoted)
                {
                    ClearHoverState();
                    QueueChromeRedraw(false);
                    if (failLogs != null)
                    {
                        for (int i = 0; i < failLogs.Count; i++)
                        {
                            _owner.Log("ExposeOverlay: RebuildThumbnailZOrder failed " + failLogs[i]);
                        }
                    }
                    _owner.Log(string.Format(
                        "ExposeOverlay: Promote ({0}) hwnd=0x{1:X} proc={2} fs={3} taskbar={4} thumbs={5} failed={6}",
                        source,
                        hwnd.ToInt64(),
                        procName,
                        pickedIsFullscreen,
                        taskbarAction,
                        regCount,
                        failCount));
                }

                return promoted;
            }

            private void RestoreOriginalZOrderFromCancel()
            {
                if (_closing || !_hasPickedWindow) return;

                string taskbarAction = "none";
                int regCount = 0;
                int failCount = 0;
                bool restored = false;
                IntPtr prevPicked = IntPtr.Zero;
                List<string> failLogs = null;

                lock (_dwmLock)
                {
                    if (_closing || _hostHwnd == IntPtr.Zero || !_hasPickedWindow) return;

                    prevPicked = _pickedWindow;
                    _pickedWindow = IntPtr.Zero;
                    _hasPickedWindow = false;

                    lock (_itemsLock)
                    {
                        _items.Sort(CompareByOriginalZOrder);
                    }

                    RebuildThumbnailZOrderLocked(
                        _initialHasFullscreenCover,
                        out taskbarAction,
                        out regCount,
                        out failCount,
                        out failLogs);
                    restored = true;
                }

                if (restored)
                {
                    if (failLogs != null)
                    {
                        for (int i = 0; i < failLogs.Count; i++)
                        {
                            _owner.Log("ExposeOverlay: RestoreOriginalZOrder failed " + failLogs[i]);
                        }
                    }
                    _owner.Log(string.Format(
                        "ExposeOverlay: RestoreOriginalZOrder (cancel) prevPicked=0x{0:X} fsCover={1} taskbar={2} thumbs={3} failed={4}",
                        prevPicked.ToInt64(),
                        _initialHasFullscreenCover,
                        taskbarAction,
                        regCount,
                        failCount));
                }
            }

            public void TryPromoteHoveredForClosingDrag(bool allowBeforeSettledOpen)
            {
                if (_closing || _hasPickedWindow) return;
                if (!allowBeforeSettledOpen && !_wasSettledOpen) return;
                if (Interlocked.CompareExchange(ref _closingDragEvalFlag, 1, 0) != 0) return;

                IntPtr validCandidate = IntPtr.Zero;
                ExposeNative.POINT cur;
                bool gotCursor = ExposeNative.GetCursorPos(out cur);

                lock (_itemsLock)
                {
                    if (gotCursor)
                    {
                        int rx = cur.x - _monitor.Left;
                        int ry = cur.y - _monitor.Top;
                        if (rx >= 0 && ry >= 0 && rx < _monitor.Width && ry < (_monitor.Height - 1))
                        {
                            Point pt = new Point(rx, ry);
                            for (int i = _items.Count - 1; i >= 0; i--)
                            {
                                ExposeItem it = _items[i];
                                if (it.Dead || it.IsBackgroundOnly) continue;
                                if (it.To.Contains(pt))
                                {
                                    validCandidate = it.Window;
                                    break;
                                }
                            }
                            if (validCandidate == IntPtr.Zero)
                            {
                                for (int i = _items.Count - 1; i >= 0; i--)
                                {
                                    ExposeItem it = _items[i];
                                    if (it.Dead || it.IsBackgroundOnly) continue;
                                    if (GetTitlePillHitRect(it.To).Contains(pt))
                                    {
                                        validCandidate = it.Window;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    else
                    {
                        IntPtr tracked = GetHoverWindow();
                        if (tracked != IntPtr.Zero)
                        {
                            for (int i = 0; i < _items.Count; i++)
                            {
                                ExposeItem it = _items[i];
                                if (!it.Dead && !it.IsBackgroundOnly && it.Window == tracked)
                                {
                                    validCandidate = tracked;
                                    break;
                                }
                            }
                        }
                    }
                }

                if (validCandidate != IntPtr.Zero)
                {
                    PromoteWindowToForefront(validCandidate, "swipe-close");
                }
                else
                {
                    _owner.Log("ExposeOverlay: closing drag over empty space (keeping original Z-order)");
                }
            }

            public void WakeAnim()
            {
                if (_closing || _stopAnim) return;
                lock (_driveLock)
                {
                    WakeAnimLocked();
                }
            }

            private void WakeAnimLocked()
            {
                if (_closing || _stopAnim) return;
                _animActive = true;
                try { _animWake.Set(); }
                catch (ObjectDisposedException) { }
            }

            public void SetDriveTarget(double p)
            {
                lock (_driveLock)
                {
                    _driven = true;
                    _target = p;
                    WakeAnimLocked();
                }
            }

            public void Settle(bool open, double releaseVelocity, bool useReleaseVelocity)
            {
                if (_closing) return;
                lock (_driveLock)
                {
                    long seq = Interlocked.Read(ref _owner._driveSeq);
                    Interlocked.Exchange(ref _settledDriveSeq, seq);
                    _lastAnimDriveSeq = seq;
                    _driven = false;
                    _goal = open ? 1.0 : 0.0;
                    if (useReleaseVelocity)
                    {
                        if (double.IsNaN(releaseVelocity) || double.IsInfinity(releaseVelocity))
                        {
                            releaseVelocity = 0.0;
                        }
                        if (releaseVelocity > MaxAbsReleaseVelocity) releaseVelocity = MaxAbsReleaseVelocity;
                        if (releaseVelocity < -MaxAbsReleaseVelocity) releaseVelocity = -MaxAbsReleaseVelocity;

                        // Blend tracked animation velocity with finger release velocity so
                        // releasing near p = 0 or after a brief pause transitions smoothly
                        // without a sudden stop/jerk hitch.
                        double blendedVel;
                        if (!open)
                        {
                            if (releaseVelocity > 0.0) releaseVelocity = 0.0;
                            double curVel = _velocity > 0.0 ? 0.0 : _velocity;
                            blendedVel = Math.Abs(releaseVelocity) < 0.01
                                ? curVel * 0.65
                                : (curVel * 0.35 + releaseVelocity * 0.65);
                            if (blendedVel > 0.0) blendedVel = 0.0;
                            if (blendedVel < -MaxAbsReleaseVelocity) blendedVel = -MaxAbsReleaseVelocity;
                        }
                        else if (_prog < 1.0)
                        {
                            if (releaseVelocity < 0.0) releaseVelocity = 0.0;
                            double curVel = _velocity < 0.0 ? 0.0 : _velocity;
                            blendedVel = Math.Abs(releaseVelocity) < 0.01
                                ? curVel * 0.65
                                : (curVel * 0.35 + releaseVelocity * 0.65);
                            if (blendedVel < 0.0) blendedVel = 0.0;
                            if (blendedVel > MaxAbsReleaseVelocity) blendedVel = MaxAbsReleaseVelocity;
                        }
                        else
                        {
                            blendedVel = _velocity * 0.35 + releaseVelocity * 0.65;
                            if (blendedVel > MaxAbsReleaseVelocity) blendedVel = MaxAbsReleaseVelocity;
                            if (blendedVel < -MaxAbsReleaseVelocity) blendedVel = -MaxAbsReleaseVelocity;
                        }
                        _velocity = blendedVel;
                    }
                    _settleSeq++;
                    WakeAnimLocked();
                }
                if (open)
                {
                    Interlocked.Exchange(ref _closingDragEvalFlag, 0);
                    if (_hasPickedWindow)
                    {
                        RestoreOriginalZOrderFromCancel();
                    }
                }
                else
                {
                    ClearHoverState();
                }
            }

            private void OnWatchdogTick(object sender, EventArgs e)
            {
                if (_closing) return;
                if (_driven && unchecked(Environment.TickCount - _owner._lastDriveTick) > (int)DragWatchdogMs)
                {
                    Settle(_prog > 0.5, 0.0, false);
                }
            }

            // ---- Natural / Organic macOS Mission Control Spatial Layout ----

            private void ComputeLayout()
            {
                List<ExposeItem> live = new List<ExposeItem>();
                lock (_itemsLock)
                {
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (!it.Dead && !it.IsBackgroundOnly)
                        {
                            live.Add(it);
                        }
                    }
                }

                int n = live.Count;
                if (n == 0)
                {
                    _lastLayoutSummary = "ExposeLayout: 0 windows";
                    return;
                }

                Stopwatch layoutSw = Stopwatch.StartNew();

                float taskbarLeft = Math.Max(0, _monitor.WorkLeft - _monitor.Left);
                float taskbarTop = Math.Max(0, _monitor.WorkTop - _monitor.Top);
                float taskbarRight = Math.Max(0, _monitor.Right - _monitor.WorkRight);
                float taskbarBottom = Math.Max(0, _monitor.Bottom - _monitor.WorkBottom);

                float marginX = (float)(52.0 * _dpi);
                float headerTop = (float)(88.0 * _dpi);
                float marginBottom = (float)(46.0 * _dpi);
                float gapX = (float)(34.0 * _dpi);
                float gapY = (float)(30.0 * _dpi);
                float halfGapX = gapX * 0.5f;
                float halfGapY = gapY * 0.5f;
                float labelReserve = (float)(42.0 * _dpi);

                float areaLeft = taskbarLeft + marginX;
                float areaTop = taskbarTop + headerTop;
                float areaW = Math.Max(140f, _monitor.Width - taskbarLeft - taskbarRight - marginX * 2f);
                float areaH = Math.Max(140f, (_monitor.Height - 1) - taskbarTop - taskbarBottom - headerTop - marginBottom);
                float areaRight = areaLeft + areaW;
                float areaBottom = areaTop + areaH;

                float workLeft = taskbarLeft;
                float workTop = taskbarTop;
                float workW = Math.Max(1f, _monitor.Width - taskbarLeft - taskbarRight);
                float workH = Math.Max(1f, (_monitor.Height - 1) - taskbarTop - taskbarBottom);

                // Work in front-most-first Z-order so tie-breaking spreads top windows cleanly left-to-right.
                ExposeItem[] ordered = new ExposeItem[n];
                for (int i = 0; i < n; i++)
                {
                    ordered[i] = live[n - 1 - i];
                }

                float[] realW = new float[n];
                float[] realH = new float[n];
                float[] rawCx = new float[n];
                float[] rawCy = new float[n];
                double totalWinArea = 0.0;
                for (int i = 0; i < n; i++)
                {
                    ExposeItem it = ordered[i];
                    realW[i] = Math.Max(1f, it.From.Width);
                    realH[i] = Math.Max(1f, it.From.Height);
                    rawCx[i] = it.From.X + realW[i] * 0.5f;
                    rawCy[i] = it.From.Y + realH[i] * 0.5f;
                    totalWinArea += (double)realW[i] * (double)realH[i];
                }

                float minThumbPx = (float)(180.0 * _dpi);
                float maxAllowedW = Math.Max(60f, areaW * 0.90f);
                float maxAllowedH = Math.Max(60f, Math.Max(60f, areaH - labelReserve) * 0.90f);

                // Start at ~0.85 for 1-3 windows; for 4+ windows compute a generous upper bound from area.
                double availArea = (double)areaW * (double)Math.Max(60f, areaH - labelReserve);
                float scale = 0.85f;
                if (n > 3 && totalWinArea > 1.0)
                {
                    double est = Math.Sqrt(availArea * 0.95 / totalWinArea);
                    if (est < 0.85) scale = (float)Math.Max(0.25, est);
                }

                float[] w = new float[n];
                float[] h = new float[n];
                float[] anchorX = new float[n];
                float[] anchorY = new float[n];
                float[] cx = new float[n];
                float[] cy = new float[n];
                float[] extW = new float[n];
                float[] extH = new float[n];
                float[] invMass = new float[n];

                const int MaxScaleSteps = 14;
                const int SpringIterations = 60;
                const int PolishIterations = 16;

                bool solved = false;
                bool usedFallback = false;
                float solvedScale = scale;
                int stepsUsed = 0;
                int finalOverlaps = 0;

                // Reusable buffers for deterministic center tie-breaking.
                int[] groupIds = new int[n];

                for (int step = 0; step < MaxScaleSteps; step++)
                {
                    stepsUsed = step + 1;
                    solvedScale = scale;

                    // 1) Compute aspect-preserving dimensions with a gentle readability floor.
                    for (int i = 0; i < n; i++)
                    {
                        float wi = realW[i] * scale;
                        float hi = realH[i] * scale;

                        float minSide = Math.Min(wi, hi);
                        float maxSide = Math.Max(wi, hi);
                        float floorTarget = Math.Min(minThumbPx, Math.Min(maxAllowedW, maxAllowedH));
                        if (scale >= 0.30f && minSide < floorTarget && maxSide < floorTarget * 2.0f)
                        {
                            float boost = floorTarget / Math.Max(1f, minSide);
                            // Keep small windows natural: never enlarge past ~0.95x real size or ~50% of avail area.
                            float maxBoostReal = Math.Max(1.0f, 0.95f / Math.Max(0.05f, scale));
                            float maxBoostAvail = Math.Min(
                                (maxAllowedW * 0.50f) / Math.Max(1f, wi),
                                (maxAllowedH * 0.50f) / Math.Max(1f, hi));
                            if (boost > maxBoostReal) boost = maxBoostReal;
                            if (maxBoostAvail > 1.0f && boost > maxBoostAvail) boost = maxBoostAvail;
                            if (boost > 1.0f)
                            {
                                wi *= boost;
                                hi *= boost;
                            }
                        }

                        if (wi > maxAllowedW || hi > maxAllowedH)
                        {
                            float cs = Math.Min(maxAllowedW / Math.Max(1f, wi), maxAllowedH / Math.Max(1f, hi));
                            wi *= cs;
                            hi *= cs;
                        }

                        w[i] = Math.Max(24f, wi);
                        h[i] = Math.Max(24f, hi);
                        extW[i] = w[i] * 0.5f + halfGapX;
                        extH[i] = (h[i] + labelReserve) * 0.5f + halfGapY;
                        invMass[i] = 1.0f / (float)Math.Sqrt(Math.Max(100.0, (double)w[i] * (double)h[i]));

                        // Anchor visually near the window's real desktop neighborhood.
                        float u = (rawCx[i] - workLeft) / workW;
                        float v = (rawCy[i] - workTop) / workH;
                        if (u < 0.08f) u = 0.08f;
                        if (u > 0.92f) u = 0.92f;
                        if (v < 0.08f) v = 0.08f;
                        if (v > 0.92f) v = 0.92f;

                        anchorX[i] = areaLeft + u * areaW;
                        anchorY[i] = areaTop + v * areaH;
                        ClampCenter(ref anchorX[i], ref anchorY[i], w[i], h[i], labelReserve, areaLeft, areaTop, areaRight, areaBottom);
                        cx[i] = anchorX[i];
                        cy[i] = anchorY[i];
                    }

                    // 2) Deterministic Z-order tie-breaking for windows sharing near-identical centers.
                    float tieDist = (float)(28.0 * _dpi);
                    for (int i = 0; i < n; i++) groupIds[i] = -1;
                    int nextGroup = 0;
                    for (int i = 0; i < n; i++)
                    {
                        if (groupIds[i] != -1) continue;
                        List<int> cluster = new List<int>();
                        cluster.Add(i);
                        groupIds[i] = nextGroup;
                        for (int j = i + 1; j < n; j++)
                        {
                            if (groupIds[j] != -1) continue;
                            if (Math.Abs(anchorX[j] - anchorX[i]) < tieDist && Math.Abs(anchorY[j] - anchorY[i]) < tieDist)
                            {
                                groupIds[j] = nextGroup;
                                cluster.Add(j);
                            }
                        }

                        int m = cluster.Count;
                        if (m >= 2)
                        {
                            float baseSpreadX = Math.Min(areaW * 0.30f, (float)(140.0 * _dpi));
                            float baseSpreadY = Math.Min(areaH * 0.16f, (float)(64.0 * _dpi));
                            for (int k = 0; k < m; k++)
                            {
                                int idx = cluster[k];
                                float offsetK = k - (m - 1) * 0.5f;
                                if (m == 2)
                                {
                                    // Two stacked windows (e.g. maximized pair) spread cleanly left-to-right.
                                    float dir = (k == 0) ? -1f : 1f;
                                    anchorX[idx] += dir * (w[idx] * 0.42f + halfGapX);
                                    anchorY[idx] += dir * (float)(10.0 * _dpi);
                                }
                                else
                                {
                                    double angle = k * 2.399963229728653; // golden angle radians
                                    float spiralR = (float)Math.Sqrt((double)(k + 1) / (double)m);
                                    anchorX[idx] += offsetK * baseSpreadX * 0.85f + (float)Math.Cos(angle) * baseSpreadX * 0.25f * spiralR;
                                    anchorY[idx] += (float)Math.Sin(angle) * baseSpreadY * spiralR;
                                }
                                ClampCenter(ref anchorX[idx], ref anchorY[idx], w[idx], h[idx], labelReserve, areaLeft, areaTop, areaRight, areaBottom);
                                cx[idx] = anchorX[idx];
                                cy[idx] = anchorY[idx];
                            }
                        }
                        nextGroup++;
                    }

                    // 3) Iterative anchor-spring + weighted overlap-repulsion relaxation.
                    int totalIters = SpringIterations + PolishIterations;
                    for (int iter = 0; iter < totalIters; iter++)
                    {
                        bool inPolish = iter >= SpringIterations;
                        if (!inPolish)
                        {
                            float springK = 0.08f * (1.0f - 0.55f * ((float)iter / (float)SpringIterations));
                            for (int i = 0; i < n; i++)
                            {
                                cx[i] += (anchorX[i] - cx[i]) * springK;
                                cy[i] += (anchorY[i] - cy[i]) * springK;
                            }
                        }

                        float pushGain = inPolish ? 1.0f : 0.72f;
                        bool anyOverlap = false;

                        for (int i = 0; i < n; i++)
                        {
                            for (int j = i + 1; j < n; j++)
                            {
                                float dx = cx[j] - cx[i];
                                float dy = cy[j] - cy[i];
                                float ox = (extW[i] + extW[j]) - Math.Abs(dx);
                                float oy = (extH[i] + extH[j]) - Math.Abs(dy);

                                if (ox > 0.25f && oy > 0.25f)
                                {
                                    anyOverlap = true;
                                    float sumInv = invMass[i] + invMass[j];
                                    float wiShare = sumInv > 0f ? (invMass[i] / sumInv) : 0.5f;
                                    float wjShare = 1.0f - wiShare;

                                    // Minimum-penetration axis with mild horizontal preference for widescreen feel.
                                    if (ox <= oy * 1.15f)
                                    {
                                        float sx = dx >= 0f ? 1f : -1f;
                                        if (Math.Abs(dx) < 0.01f) sx = (i < j) ? 1f : -1f;
                                        float shift = ox * pushGain;
                                        cx[i] -= sx * shift * wiShare;
                                        cx[j] += sx * shift * wjShare;
                                    }
                                    else
                                    {
                                        float sy = dy >= 0f ? 1f : -1f;
                                        if (Math.Abs(dy) < 0.01f) sy = (i < j) ? 1f : -1f;
                                        float shift = oy * pushGain;
                                        cy[i] -= sy * shift * wiShare;
                                        cy[j] += sy * shift * wjShare;
                                    }
                                }
                            }
                        }

                        for (int i = 0; i < n; i++)
                        {
                            ClampCenter(ref cx[i], ref cy[i], w[i], h[i], labelReserve, areaLeft, areaTop, areaRight, areaBottom);
                        }

                        if (inPolish && !anyOverlap)
                        {
                            break;
                        }
                    }

                    finalOverlaps = CountLayoutOverlaps(cx, cy, extW, extH, n);
                    if (finalOverlaps == 0)
                    {
                        solved = true;
                        break;
                    }

                    scale *= 0.90f;
                }

                if (solved)
                {
                    // 4) Final gentle centering pass: center the union bounding box inside availRect.
                    float uLeft = float.MaxValue;
                    float uTop = float.MaxValue;
                    float uRight = float.MinValue;
                    float uBottom = float.MinValue;

                    for (int i = 0; i < n; i++)
                    {
                        float cardL = cx[i] - w[i] * 0.5f;
                        float cardR = cx[i] + w[i] * 0.5f;
                        float visT = cy[i] - (h[i] + labelReserve) * 0.5f;
                        float visB = cy[i] + (h[i] + labelReserve) * 0.5f;
                        if (cardL < uLeft) uLeft = cardL;
                        if (cardR > uRight) uRight = cardR;
                        if (visT < uTop) uTop = visT;
                        if (visB > uBottom) uBottom = visB;
                    }

                    float shiftX = (areaLeft + areaRight) * 0.5f - (uLeft + uRight) * 0.5f;
                    float shiftY = (areaTop + areaBottom) * 0.5f - (uTop + uBottom) * 0.5f;

                    // Clamp shift so no box leaves availRect.
                    if (uLeft + shiftX < areaLeft) shiftX = areaLeft - uLeft;
                    if (uRight + shiftX > areaRight) shiftX = areaRight - uRight;
                    if (uTop + shiftY < areaTop) shiftY = areaTop - uTop;
                    if (uBottom + shiftY > areaBottom) shiftY = areaBottom - uBottom;

                    lock (_itemsLock)
                    {
                        for (int i = 0; i < n; i++)
                        {
                            float cardX = cx[i] + shiftX - w[i] * 0.5f;
                            float cardY = cy[i] + shiftY - (h[i] + labelReserve) * 0.5f;
                            ordered[i].To = new RectangleF(cardX, cardY, w[i], h[i]);
                        }
                    }
                }
                else
                {
                    // Guaranteed zero-overlap row-pack fallback for extreme window counts (e.g. 20-30).
                    usedFallback = true;
                    lock (_itemsLock)
                    {
                        ComputeRowPackFallback(ordered, areaLeft, areaTop, areaW, areaH, gapX, gapY, labelReserve);
                    }
                    finalOverlaps = 0;
                }

                layoutSw.Stop();

                StringBuilder sb = new StringBuilder();
                sb.Append(string.Format(
                    "ExposeLayout: mode={0} n={1} scale={2:F3} steps={3} overlaps={4} ms={5:F2} avail=({6:F0},{7:F0},{8:F0}x{9:F0})",
                    usedFallback ? "fallback-rowpack" : "natural-spatial",
                    n,
                    solvedScale,
                    stepsUsed,
                    finalOverlaps,
                    layoutSw.Elapsed.TotalMilliseconds,
                    areaLeft,
                    areaTop,
                    areaW,
                    areaH));
                for (int i = 0; i < n; i++)
                {
                    ExposeItem it = ordered[i];
                    string shortName = it.ProcessName ?? "App";
                    if (shortName.Length > 18) shortName = shortName.Substring(0, 18);
                    sb.Append(string.Format(
                        " | [{0}:{1}] {2:F0}x{3:F0}->({4:F0},{5:F0} {6:F0}x{7:F0})",
                        i,
                        shortName,
                        it.From.Width,
                        it.From.Height,
                        it.To.X,
                        it.To.Y,
                        it.To.Width,
                        it.To.Height));
                }
                _lastLayoutSummary = sb.ToString();
            }

            private static void ClampCenter(
                ref float cx,
                ref float cy,
                float w,
                float h,
                float labelReserve,
                float areaLeft,
                float areaTop,
                float areaRight,
                float areaBottom)
            {
                float hw = w * 0.5f;
                float hh = (h + labelReserve) * 0.5f;
                float minX = areaLeft + hw;
                float maxX = areaRight - hw;
                float minY = areaTop + hh;
                float maxY = areaBottom - hh;

                if (minX > maxX) cx = (areaLeft + areaRight) * 0.5f;
                else if (cx < minX) cx = minX;
                else if (cx > maxX) cx = maxX;

                if (minY > maxY) cy = (areaTop + areaBottom) * 0.5f;
                else if (cy < minY) cy = minY;
                else if (cy > maxY) cy = maxY;
            }

            private static int CountLayoutOverlaps(float[] cx, float[] cy, float[] extW, float[] extH, int n)
            {
                int overlaps = 0;
                for (int i = 0; i < n; i++)
                {
                    for (int j = i + 1; j < n; j++)
                    {
                        float ox = (extW[i] + extW[j]) - Math.Abs(cx[j] - cx[i]);
                        float oy = (extH[i] + extH[j]) - Math.Abs(cy[j] - cy[i]);
                        if (ox > 0.5f && oy > 0.5f)
                        {
                            overlaps++;
                        }
                    }
                }
                return overlaps;
            }

            private static void ComputeRowPackFallback(
                ExposeItem[] ordered,
                float areaLeft,
                float areaTop,
                float areaW,
                float areaH,
                float gapX,
                float gapY,
                float labelReserve)
            {
                int n = ordered.Length;
                List<ExposeItem> orderedList = new List<ExposeItem>(ordered);

                int bestRows = 1;
                double bestScore = -1.0;
                List<List<ExposeItem>> bestRowBuckets = null;
                float[] bestRowHeights = null;
                List<RectangleF[]> bestRowRects = null;

                int maxRows = Math.Min(n, 6);
                for (int rows = 1; rows <= maxRows; rows++)
                {
                    List<List<ExposeItem>> buckets = PartitionBalanced(orderedList, rows);
                    float usableH = areaH - gapY * (rows - 1);
                    if (usableH <= 20f) continue;

                    float rowSlotH = usableH / rows;
                    float cardSlotH = rowSlotH - labelReserve;
                    if (cardSlotH <= 24f) continue;

                    double minScale = double.MaxValue;
                    double sumScale = 0.0;
                    float[] rowHeights = new float[rows];
                    List<RectangleF[]> rowRects = new List<RectangleF[]>(rows);
                    bool valid = true;

                    for (int r = 0; r < rows; r++)
                    {
                        List<ExposeItem> row = buckets[r];
                        int cols = row.Count;
                        float usableW = areaW - gapX * (cols - 1);
                        if (usableW <= 20f) { valid = false; break; }

                        float colSlotW = usableW / cols;
                        RectangleF[] rects = new RectangleF[cols];
                        float maxCardH = 0f;

                        for (int c = 0; c < cols; c++)
                        {
                            ExposeItem it = row[c];
                            float rw = Math.Max(1f, it.From.Width);
                            float rh = Math.Max(1f, it.From.Height);
                            float s = Math.Min(0.85f, Math.Min(colSlotW / rw, cardSlotH / rh));
                            float cw = rw * s;
                            float ch = rh * s;
                            if (s < minScale) minScale = s;
                            sumScale += s;
                            rects[c] = new RectangleF(0f, 0f, cw, ch);
                            if (ch > maxCardH) maxCardH = ch;
                        }

                        rowHeights[r] = maxCardH + labelReserve;
                        rowRects.Add(rects);
                    }

                    if (!valid) continue;

                    double avgScale = sumScale / n;
                    double score = minScale * 0.7 + avgScale * 0.3;
                    if (score > bestScore)
                    {
                        bestScore = score;
                        bestRows = rows;
                        bestRowBuckets = buckets;
                        bestRowHeights = rowHeights;
                        bestRowRects = rowRects;
                    }
                }

                if (bestRowBuckets == null) return;

                float totalBlockH = 0f;
                for (int r = 0; r < bestRows; r++)
                {
                    totalBlockH += bestRowHeights[r];
                }
                totalBlockH += gapY * (bestRows - 1);

                float curY = areaTop + Math.Max(0f, (areaH - totalBlockH) * 0.5f);

                for (int r = 0; r < bestRows; r++)
                {
                    List<ExposeItem> row = bestRowBuckets[r];
                    RectangleF[] rects = bestRowRects[r];
                    int cols = row.Count;

                    float rowWidth = 0f;
                    for (int c = 0; c < cols; c++)
                    {
                        rowWidth += rects[c].Width;
                    }
                    rowWidth += gapX * (cols - 1);

                    float curX = areaLeft + (areaW - rowWidth) * 0.5f;
                    float rowCardH = bestRowHeights[r] - labelReserve;

                    for (int c = 0; c < cols; c++)
                    {
                        float cw = rects[c].Width;
                        float ch = rects[c].Height;
                        float y = curY + (rowCardH - ch) * 0.5f;
                        row[c].To = new RectangleF(curX, y, cw, ch);
                        curX += cw + gapX;
                    }

                    curY += bestRowHeights[r] + gapY;
                }
            }

            private static List<List<ExposeItem>> PartitionBalanced(List<ExposeItem> items, int rows)
            {
                List<List<ExposeItem>> result = new List<List<ExposeItem>>(rows);
                int n = items.Count;
                int baseCount = n / rows;
                int extra = n % rows;
                int idx = 0;
                for (int r = 0; r < rows; r++)
                {
                    int take = baseCount + (r < extra ? 1 : 0);
                    List<ExposeItem> row = new List<ExposeItem>(take);
                    for (int c = 0; c < take && idx < n; c++)
                    {
                        row.Add(items[idx++]);
                    }
                    result.Add(row);
                }
                return result;
            }

            // ---- Rubber-Band Mapping & Interpolation ----

            // 1:1 linear inside [0..1], subtle macOS-style elastic pull past 1.0.
            private static double VisualProgress(double raw)
            {
                if (raw <= 0.0) return 0.0;
                if (raw <= 1.0) return raw;
                double over = raw - 1.0;
                return 1.0 + 0.075 * (1.0 - Math.Exp(-over * 3.0));
            }

            private RectangleF InterpolateRect(ExposeItem it, double visualProg)
            {
                float p = (float)visualProg;
                float x = it.From.X + (it.To.X - it.From.X) * p;
                float y = it.From.Y + (it.To.Y - it.From.Y) * p;
                float w = it.From.Width + (it.To.Width - it.From.Width) * p;
                float h = it.From.Height + (it.To.Height - it.From.Height) * p;

                // Subtle extra pull-in during overscroll (> 1.0).
                if (visualProg > 1.0)
                {
                    float extra = (float)(visualProg - 1.0);
                    float cx = x + w * 0.5f;
                    float cy = y + h * 0.5f;
                    float scale = 1.0f - extra * 0.45f;
                    w *= scale;
                    h *= scale;
                    x = cx - w * 0.5f;
                    y = cy - h * 0.5f;
                }

                if (w < 1f) w = 1f;
                if (h < 1f) h = 1f;
                return new RectangleF(x, y, w, h);
            }

            // ---- DwmFlush-Paced Animation Thread ----

            private void AnimLoop()
            {
                Stopwatch watch = Stopwatch.StartNew();
                long lastTicks = watch.ElapsedTicks;
                double freq = Stopwatch.Frequency;
                int deadCheckCounter = 0;
                bool hoverRefreshedForCurrentOpen = false;

                try
                {
                    while (!_stopAnim && !_closing)
                    {
                        bool shouldSleep = false;
                        bool isDriven = false;
                        double driveTarget = 0.0;
                        double settleGoal = 0.0;
                        int frameSettleSeq = 0;
                        long frameDriveSeq = 0;
                        lock (_driveLock)
                        {
                            long latestSeq = Interlocked.Read(ref _owner._driveSeq);
                            long settledSeq = Interlocked.Read(ref _settledDriveSeq);
                            bool hasFreshDrive = (latestSeq != _lastAnimDriveSeq && latestSeq > settledSeq);
                            bool hasFreshSettle = (_settleSeq != _lastAnimSettleSeq);
                            if (hasFreshDrive || hasFreshSettle)
                            {
                                _animActive = true;
                            }

                            if (!_animActive)
                            {
                                shouldSleep = true;
                                try { _animWake.Reset(); }
                                catch (ObjectDisposedException) { }
                            }
                            else
                            {
                                // Drain the latest lock-free Drive() sample (QA B2 fix:
                                // re-engage _driven = true whenever a new closing/opening
                                // Drive() arrives after an earlier Settle()).
                                if (hasFreshDrive)
                                {
                                    _lastAnimDriveSeq = latestSeq;
                                    _target = BitConverter.Int64BitsToDouble(Interlocked.Read(ref _owner._pendingDriveBits));
                                    _driven = true;
                                }
                                frameDriveSeq = latestSeq;
                                frameSettleSeq = _settleSeq;
                                _lastAnimSettleSeq = frameSettleSeq;
                                isDriven = _driven;
                                driveTarget = _target;
                                settleGoal = _goal;
                            }
                        }

                        if (shouldSleep)
                        {
                            if (_stopAnim || _closing) break;
                            try { _animWake.Wait(120); }
                            catch (ObjectDisposedException) { break; }
                            lastTicks = watch.ElapsedTicks;
                            continue;
                        }

                        if (isDriven)
                        {
                            hoverRefreshedForCurrentOpen = false;
                            if (_wasSettledOpen
                                && driveTarget < 0.999
                                && !_hasPickedWindow
                                && Thread.VolatileRead(ref _closingDragEvalFlag) == 0)
                            {
                                TryPromoteHoveredForClosingDrag(false);
                            }
                        }
                        else if (settleGoal < 0.99)
                        {
                            hoverRefreshedForCurrentOpen = false;
                        }

                        bool slewClamp = _owner.UseSmoothOpenSlewClamp;

                        long now = watch.ElapsedTicks;
                        double rawDt = (now - lastTicks) / freq;
                        lastTicks = now;
                        if (rawDt < 0.001) rawDt = _displayDt;
                        if (slewClamp)
                        {
                            // Cap single-frame integration dt to 18 ms (~1 VSync) so an
                            // open/wake stall never jumps multiple frames at once.
                            if (rawDt > 0.018) rawDt = 0.018;
                        }
                        else
                        {
                            if (rawDt > 0.05) rawDt = 0.05;
                        }

                        // Smooth per-frame slew ceiling (only when slewClamp is set) so even
                        // an instant fast flick renders a silky ~140-160 ms fade of the
                        // taskbar, desktop blur, and window tiles instead of popping past the
                        // fade range in a single frame.
                        double maxProgStep = Math.Max(0.055, rawDt * 6.5);

                        bool reachedRest = false;
                        if (isDriven)
                        {
                            double diff = driveTarget - _prog;
                            if (Math.Abs(diff) < 0.0008)
                            {
                                _prog = driveTarget;
                                _velocity *= 0.5;
                                if (Math.Abs(_velocity) < 0.02) _velocity = 0.0;
                                reachedRest = true;
                            }
                            else if (slewClamp)
                            {
                                // Smooth responsive tracking with slew cap to prevent
                                // first-frame jumps after overlay registration latency.
                                double alpha = 1.0 - Math.Exp(-rawDt * 45.0);
                                double step = diff * alpha;
                                if (step > maxProgStep) step = maxProgStep;
                                else if (step < -maxProgStep) step = -maxProgStep;
                                _velocity = _velocity * 0.55 + (step / rawDt) * 0.45;
                                _prog += step;
                            }
                            else
                            {
                                // Tight 1:1 tracking with tiny exponential smoothing to remove raw jitter.
                                double alpha = 1.0 - Math.Exp(-rawDt * 140.0);
                                double step = diff * alpha;
                                _velocity = _velocity * 0.55 + (step / rawDt) * 0.45;
                                _prog += step;
                            }
                        }
                        else if (slewClamp)
                        {
                            double prevProg = _prog;
                            Spring1D spring = new Spring1D(_prog, _velocity);
                            spring.Step(settleGoal, SpringOmega, SpringZeta, rawDt);
                            double sStep = spring.Value - prevProg;
                            if (sStep > maxProgStep)
                            {
                                _prog = prevProg + maxProgStep;
                                _velocity = maxProgStep / rawDt;
                            }
                            else if (sStep < -maxProgStep)
                            {
                                _prog = prevProg - maxProgStep;
                                _velocity = -maxProgStep / rawDt;
                            }
                            else
                            {
                                _velocity = spring.Velocity;
                                _prog = spring.Value;
                            }
                            if (_prog < 0.0) _prog = 0.0;
                            if (_prog > 1.15) _prog = 1.15;

                            if (Math.Abs(_prog - settleGoal) < 0.001 && Math.Abs(_velocity) < 0.01)
                            {
                                _prog = settleGoal;
                                _velocity = 0.0;
                                reachedRest = true;
                            }

                            if (settleGoal >= 0.99 && _prog >= 0.95)
                            {
                                _wasSettledOpen = true;
                                if (!hoverRefreshedForCurrentOpen)
                                {
                                    hoverRefreshedForCurrentOpen = true;
                                    _owner.PostToUi(RefreshHoverFromCursor);
                                }
                            }
                        }
                        else
                        {
                            Spring1D spring = new Spring1D(_prog, _velocity);
                            spring.Step(settleGoal, SpringOmega, SpringZeta, rawDt);
                            _velocity = spring.Velocity;
                            _prog = spring.Value;
                            if (_prog < 0.0) _prog = 0.0;
                            if (_prog > 1.15) _prog = 1.15;

                            if (spring.IsSettled(settleGoal))
                            {
                                _prog = settleGoal;
                                _velocity = 0.0;
                                reachedRest = true;
                            }

                            if (settleGoal >= 0.99 && _prog >= 0.95)
                            {
                                _wasSettledOpen = true;
                                if (!hoverRefreshedForCurrentOpen)
                                {
                                    hoverRefreshedForCurrentOpen = true;
                                    _owner.PostToUi(RefreshHoverFromCursor);
                                }
                            }
                        }

                        // Periodically notice if a window closed underneath us while Expose is open.
                        deadCheckCounter++;
                        if (deadCheckCounter >= 12)
                        {
                            deadCheckCounter = 0;
                            PruneDeadWindowsAsyncIfNeeded();
                        }

                        ApplyDwmFrame(_prog);

                        if (Math.Abs(_prog - _lastRenderedProg) > 0.004 || reachedRest)
                        {
                            QueueChromeRedraw(false);
                        }

                        if (!isDriven && settleGoal <= 0.0 && _prog <= 0.001)
                        {
                            bool stillClosing;
                            lock (_driveLock)
                            {
                                stillClosing = (_settleSeq == frameSettleSeq && Interlocked.Read(ref _owner._driveSeq) == frameDriveSeq);
                            }
                            if (stillClosing)
                            {
                                _prog = 0.0;
                                _velocity = 0.0;
                                ApplyDwmFrame(0.0);
                                _owner.PostToUi(FinishClose);
                                return;
                            }
                        }

                        if (reachedRest)
                        {
                            lock (_driveLock)
                            {
                                if (_settleSeq == frameSettleSeq && Interlocked.Read(ref _owner._driveSeq) == frameDriveSeq)
                                {
                                    _animActive = false;
                                }
                            }
                        }

                        // Paced strictly to the compositor refresh (60 / 120 / 144 Hz tear-free).
                        if (ExposeNative.DwmFlush() != 0)
                        {
                            Thread.Sleep(4);
                        }
                    }
                }
                catch (Exception ex)
                {
                    _owner.Log("ExposeOverlay: anim thread error: " + ex.Message);
                }
            }

            private void PruneDeadWindowsAsyncIfNeeded()
            {
                bool foundDead = false;
                lock (_itemsLock)
                {
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (!it.Dead && !ExposeNative.IsWindow(it.Window))
                        {
                            it.Dead = true;
                            foundDead = true;
                        }
                    }
                }
                if (foundDead)
                {
                    _owner.PostToUi(RemoveDeadWindowsOnUi);
                }
            }

            private void RemoveDeadWindowsOnUi()
            {
                if (_closing) return;
                bool changed = false;
                lock (_itemsLock)
                {
                    for (int i = _items.Count - 1; i >= 0; i--)
                    {
                        if (_items[i].Dead)
                        {
                            ReleaseItem(_items[i]);
                            _items.RemoveAt(i);
                            changed = true;
                        }
                    }
                }
                if (!changed) return;

                if (ActiveItemCount == 0)
                {
                    _restoreFocus = false;
                    FinishClose();
                    return;
                }
                ClearHoverState();
                ComputeLayout();
                ApplyDwmFrame(_prog);
                RenderChromeIfNeeded(true);
            }

            private void ApplyDwmFrame(double rawProg)
            {
                lock (_dwmLock)
                {
                    ApplyDwmFrameLocked(rawProg, false);
                }
            }

            private void ApplyDwmFrameLocked(double rawProg)
            {
                ApplyDwmFrameLocked(rawProg, false);
            }

            private void ApplyDwmFrameLocked(double rawProg, bool allowClosingOpaque)
            {
                if ((!allowClosingOpaque && _closing) || _hostHwnd == IntPtr.Zero) return;

                double vp = VisualProgress(rawProg);
                double p01 = rawProg < 0.0 ? 0.0 : (rawProg > 1.0 ? 1.0 : rawProg);
                bool keepOpaqueForPick = allowClosingOpaque || (_pickedWindow != IntPtr.Zero);

                // 1) Fade desktop thumbnail down smoothly to reveal blurred wallpaper/scrim
                //    (or ~0.28 desktop / ~0.72 dim when no blurred wallpaper is available).
                //    When _hasDesktopThumb is true, keep hostAlpha at 255 throughout motion so
                //    moving windows never ghost against the real desktop (exact p = 0.0 geometry
                //    matches the live desktop 1:1); FinishClose performs a stationary dissolve.
                if (_hasDesktopThumb && _desktopThumb != IntPtr.Zero)
                {
                    byte hostAlpha = 255;
                    if (hostAlpha != _lastHostAlpha)
                    {
                        _lastHostAlpha = hostAlpha;
                        ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, hostAlpha, ExposeNative.LWA_ALPHA);
                    }

                    // macOS-faithful: keep the live desktop fully opaque throughout the
                    // motion (no fade-to-dark) for both Mission Control and App Expose.
                    byte deskAlpha = 255;
                    ExposeNative.DWM_THUMBNAIL_PROPERTIES dp = new ExposeNative.DWM_THUMBNAIL_PROPERTIES();
                    dp.dwFlags = ExposeNative.DWM_TNP_RECTDESTINATION
                        | ExposeNative.DWM_TNP_RECTSOURCE
                        | ExposeNative.DWM_TNP_OPACITY
                        | ExposeNative.DWM_TNP_VISIBLE
                        | ExposeNative.DWM_TNP_SOURCECLIENTAREAONLY;
                    dp.rcDestination = new ExposeNative.RECT
                    {
                        Left = 0,
                        Top = 0,
                        Right = _monitor.Width,
                        Bottom = _monitor.Height - 1
                    };
                    dp.rcSource = _desktopSource;
                    dp.opacity = deskAlpha;
                    dp.fVisible = true;
                    dp.fSourceClientAreaOnly = false;
                    ExposeNative.DwmUpdateThumbnailProperties(_desktopThumb, ref dp);
                }
                else
                {
                    // Fallback without live desktop capture: fade overlay window alpha smoothly.
                    byte hostAlpha = keepOpaqueForPick
                        ? (byte)255
                        : (byte)Math.Round(255.0 * SmoothStep(0.0, 0.35, p01));
                    if (hostAlpha != _lastHostAlpha)
                    {
                        _lastHostAlpha = hostAlpha;
                        ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, hostAlpha, ExposeNative.LWA_ALPHA);
                    }
                }

                // 2) Update every window thumbnail's exact interpolated destination rect.
                // Background-only windows (App Expose) stay pinned at From and fade out by p01 = 0.50.
                // New P1-4a fix: copy value snapshots (Thumb, Source, From, To) inside
                // _itemsLock so ComputeLayout() reflows on the UI thread can never cause
                // torn 16-byte RectangleF reads on the animation thread.
                byte bgAlpha = (byte)Math.Round(255.0 * (1.0 - SmoothStep(0.0, 0.50, p01)));
                DwmFrameSnap[] snap;
                int snapCount = 0;
                lock (_itemsLock)
                {
                    snap = new DwmFrameSnap[_items.Count];
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (it.Thumb == IntPtr.Zero || it.Dead) continue;
                        DwmFrameSnap s;
                        s.Thumb = it.Thumb;
                        s.Source = it.Source;
                        s.From = it.From;
                        s.To = it.To;
                        s.IsBackgroundOnly = it.IsBackgroundOnly;
                        snap[snapCount++] = s;
                    }
                }

                for (int i = 0; i < snapCount; i++)
                {
                    DwmFrameSnap it = snap[i];
                    RectangleF rf = it.IsBackgroundOnly ? it.From : InterpolateRect(it.From, it.To, vp);
                    byte itemAlpha = it.IsBackgroundOnly ? bgAlpha : (byte)255;
                    int l = (int)Math.Round(rf.Left);
                    int t = (int)Math.Round(rf.Top);
                    int r = (int)Math.Round(rf.Right);
                    int b = (int)Math.Round(rf.Bottom);
                    if (r <= l) r = l + 1;
                    if (b <= t) b = t + 1;

                    ExposeNative.DWM_THUMBNAIL_PROPERTIES props = new ExposeNative.DWM_THUMBNAIL_PROPERTIES();
                    props.dwFlags = ExposeNative.DWM_TNP_RECTDESTINATION
                        | ExposeNative.DWM_TNP_RECTSOURCE
                        | ExposeNative.DWM_TNP_OPACITY
                        | ExposeNative.DWM_TNP_VISIBLE
                        | ExposeNative.DWM_TNP_SOURCECLIENTAREAONLY;
                    props.rcDestination = new ExposeNative.RECT { Left = l, Top = t, Right = r, Bottom = b };
                    props.rcSource = it.Source;
                    props.opacity = itemAlpha;
                    props.fVisible = itemAlpha > 0;
                    props.fSourceClientAreaOnly = false;
                    ExposeNative.DwmUpdateThumbnailProperties(it.Thumb, ref props);
                }

                // 3a) Feature A: slide the blurred taskbar curtain off its docked edge at
                //     FULL opacity (preferred path). This keeps the real Acrylic blur and
                //     moves the strip out of screen instead of fading it from thin air.
                if (_hasTbCurtain && _tbCurtainHwnd != IntPtr.Zero)
                {
                    double tbSlide = SmoothStep(0.0, 0.85, p01);
                    int dx = (int)Math.Round(_tbSlideAxisX * _tbCurtainW * tbSlide);
                    int dy = (int)Math.Round(_tbSlideAxisY * _tbCurtainH * tbSlide);
                    byte tbAlpha = (_tbCurtainSuppressed || tbSlide >= 1.0) ? (byte)0 : (byte)255;
                    if (!_tbCurtainSuppressed && (dx != _lastTbOffX || dy != _lastTbOffY))
                    {
                        ExposeNative.SetWindowPos(_tbCurtainHwnd, IntPtr.Zero,
                            _tbCurtainX + dx, _tbCurtainY + dy, 0, 0,
                            ExposeNative.SWP_NOSIZE | ExposeNative.SWP_NOZORDER | ExposeNative.SWP_NOACTIVATE | ExposeNative.SWP_ASYNCWINDOWPOS);
                        _lastTbOffX = dx;
                        _lastTbOffY = dy;
                    }
                    if (tbAlpha != _lastTbAlpha)
                    {
                        ExposeNative.SetLayeredWindowAttributes(_tbCurtainHwnd, 0, tbAlpha, ExposeNative.LWA_ALPHA);
                        _lastTbAlpha = tbAlpha;
                    }
                }

                // 3b) Render the taskbar thumbnail on top, sliding it off its docked edge at
                //     FULL opacity (same unhurried glide as the curtain). Fallback only when
                //     the blurred curtain is unavailable.
                if (!_hasTbCurtain && _hasTaskbarThumb && _taskbarThumb != IntPtr.Zero)
                {
                    double tbSlide = SmoothStep(0.0, 0.85, p01);
                    int dx = (int)Math.Round(_tbSlideAxisX * _taskbarFrom.Width * tbSlide);
                    int dy = (int)Math.Round(_tbSlideAxisY * _taskbarFrom.Height * tbSlide);
                    byte tbAlpha = _tbCurtainSuppressed ? (byte)0 : (byte)255;
                    int tl = (int)Math.Round(_taskbarFrom.Left) + dx;
                    int tt = (int)Math.Round(_taskbarFrom.Top) + dy;
                    int tr = (int)Math.Round(_taskbarFrom.Right) + dx;
                    int tb = (int)Math.Round(_taskbarFrom.Bottom) + dy;
                    if (tr <= tl) tr = tl + 1;
                    if (tb <= tt) tb = tt + 1;

                    ExposeNative.DWM_THUMBNAIL_PROPERTIES tp = new ExposeNative.DWM_THUMBNAIL_PROPERTIES();
                    tp.dwFlags = ExposeNative.DWM_TNP_RECTDESTINATION
                        | ExposeNative.DWM_TNP_RECTSOURCE
                        | ExposeNative.DWM_TNP_OPACITY
                        | ExposeNative.DWM_TNP_VISIBLE
                        | ExposeNative.DWM_TNP_SOURCECLIENTAREAONLY;
                    tp.rcDestination = new ExposeNative.RECT { Left = tl, Top = tt, Right = tr, Bottom = tb };
                    tp.rcSource = _taskbarSource;
                    tp.opacity = tbAlpha;
                    tp.fVisible = tbAlpha > 0 && tbSlide < 1.0;
                    tp.fSourceClientAreaOnly = false;
                    ExposeNative.DwmUpdateThumbnailProperties(_taskbarThumb, ref tp);
                }
            }

            private struct DwmFrameSnap
            {
                public IntPtr Thumb;
                public ExposeNative.RECT Source;
                public RectangleF From;
                public RectangleF To;
                public bool IsBackgroundOnly;
            }

            private static RectangleF InterpolateRect(RectangleF fromRect, RectangleF toRect, double visualProg)
            {
                float p = (float)visualProg;
                float x = fromRect.X + (toRect.X - fromRect.X) * p;
                float y = fromRect.Y + (toRect.Y - fromRect.Y) * p;
                float w = fromRect.Width + (toRect.Width - fromRect.Width) * p;
                float h = fromRect.Height + (toRect.Height - fromRect.Height) * p;

                if (visualProg > 1.0)
                {
                    float extra = (float)(visualProg - 1.0);
                    float cx = x + w * 0.5f;
                    float cy = y + h * 0.5f;
                    float scale = 1.0f - extra * 0.45f;
                    w *= scale;
                    h *= scale;
                    x = cx - w * 0.5f;
                    y = cy - h * 0.5f;
                }

                if (w < 1f) w = 1f;
                if (h < 1f) h = 1f;
                return new RectangleF(x, y, w, h);
            }

            // ---- Chrome Rendering (Header Pill, Apple-Blue Glow, Title Pills, Icons, Close x) ----

            private void QueueChromeRedraw(bool force)
            {
                if (_closing || _chromeForm == null || !_chromeForm.IsHandleCreated) return;
                _owner.PostToUi(delegate
                {
                    RenderChromeIfNeeded(force);
                });
            }

            private void RenderChromeIfNeeded(bool force)
            {
                if (_closing || _chromeForm == null || _chromeForm.IsDisposed) return;

                double p = _prog;
                int hoverIdx = _hoverIndex;
                bool hoverClose = _hoverClose;
                int count = ActiveItemCount;
                bool changed = force
                    || Math.Abs(p - _lastRenderedProg) > 0.004
                    || hoverIdx != _lastRenderedHover
                    || hoverClose != _lastRenderedHoverClose
                    || _iconsLoaded != _lastRenderedIcons
                    || count != _lastRenderedCount;

                if (!changed) return;

                _lastRenderedProg = p;
                _lastRenderedHover = hoverIdx;
                _lastRenderedHoverClose = hoverClose;
                _lastRenderedIcons = _iconsLoaded;
                _lastRenderedCount = count;

                double vp = VisualProgress(p);
                double p01 = p < 0.0 ? 0.0 : (p > 1.0 ? 1.0 : p);

                // Fade chrome in cleanly between progress 0.25 and 0.90.
                double headerAlpha = SmoothStep(0.20, 0.85, p01);
                double labelsAlpha = SmoothStep(0.40, 0.92, p01);
                double ringAlpha = SmoothStep(0.60, 0.98, p01);

                using (Graphics g = _chromeForm.BeginFrame())
                {
                    if (g == null) return;
                    g.SmoothingMode = SmoothingMode.AntiAlias;
                    g.TextRenderingHint = TextRenderingHint.AntiAliasGridFit;
                    g.InterpolationMode = InterpolationMode.HighQualityBicubic;

                    if (headerAlpha > 0.01)
                    {
                        DrawHeaderPill(g, headerAlpha, count);
                    }

                    if (labelsAlpha > 0.01 || ringAlpha > 0.01)
                    {
                        ExposeItem[] snap;
                        lock (_itemsLock)
                        {
                            snap = _items.ToArray();
                        }

                        bool allowHover = !_driven && _goal >= 0.99 && p >= 0.95;

                        for (int i = 0; i < snap.Length; i++)
                        {
                            ExposeItem it = snap[i];
                            if (it.Dead || it.IsBackgroundOnly) continue;
                            bool hovered = allowHover && (i == hoverIdx);
                            RectangleF cardRect = InterpolateRect(it, vp);

                            // Subtle resting outline for separation on bright/dark wallpapers.
                            if (!hovered && ringAlpha > 0.01)
                            {
                                DrawCardOutline(g, cardRect, ringAlpha);
                            }

                            if (labelsAlpha > 0.01)
                            {
                                DrawTitlePill(g, it, cardRect, labelsAlpha, hovered);
                            }
                        }

                        // Draw hovered Apple-blue glow ring & close x button on top of all other chrome.
                        if (allowHover && hoverIdx >= 0 && hoverIdx < snap.Length && ringAlpha > 0.01)
                        {
                            ExposeItem hItem = snap[hoverIdx];
                            if (!hItem.Dead && !hItem.IsBackgroundOnly)
                            {
                                RectangleF hRect = InterpolateRect(hItem, vp);
                                DrawHoverGlowRing(g, hRect, ringAlpha);
                                DrawCloseButton(g, hRect, ringAlpha, hoverClose);
                            }
                        }
                    }
                }

                _chromeForm.PresentFrame(_monitor.Left, _monitor.Top, 255);
            }

            private void DrawHeaderPill(Graphics g, double alpha, int count)
            {
                string title = _appOnly && !string.IsNullOrEmpty(_appName)
                    ? ("App Expos\u00e9 \u00b7 " + _appName)
                    : "Mission Control";
                string sub = count == 1 ? "1 window" : string.Format("{0} windows", count);

                SizeF titleSz = g.MeasureString(title, _headerFont);
                SizeF subSz = g.MeasureString(sub, _headerSubFont);

                float padX = (float)(20.0 * _dpi);
                float gap = (float)(12.0 * _dpi);
                float sepW = (float)(1.0 * _dpi);
                float pillH = (float)(38.0 * _dpi);
                float pillW = padX * 2f + titleSz.Width + gap + sepW + gap + subSz.Width;
                float x = (_monitor.Width - pillW) * 0.5f;
                float slide = (float)((1.0 - alpha) * -10.0 * _dpi);
                float y = (float)(26.0 * _dpi) + slide;

                RectangleF rect = new RectangleF(x, y, pillW, pillH);
                using (GraphicsPath path = RoundedRect(rect, pillH * 0.5f))
                {
                    Color fill = _darkMode
                        ? Color.FromArgb((int)(210 * alpha), 24, 26, 34)
                        : Color.FromArgb((int)(225 * alpha), 248, 249, 252);
                    Color border = _darkMode
                        ? Color.FromArgb((int)(65 * alpha), 255, 255, 255)
                        : Color.FromArgb((int)(55 * alpha), 15, 20, 30);
                    Color fg = _darkMode
                        ? Color.FromArgb((int)(248 * alpha), 255, 255, 255)
                        : Color.FromArgb((int)(242 * alpha), 22, 24, 30);
                    Color subFg = _darkMode
                        ? Color.FromArgb((int)(168 * alpha), 210, 218, 232)
                        : Color.FromArgb((int)(165 * alpha), 62, 70, 88);

                    using (SolidBrush br = new SolidBrush(fill)) g.FillPath(br, path);
                    using (Pen pen = new Pen(border, Math.Max(1f, (float)_dpi))) g.DrawPath(pen, path);

                    float tx = x + padX;
                    using (SolidBrush tb = new SolidBrush(fg))
                    {
                        g.DrawString(title, _headerFont, tb, tx, y + (pillH - titleSz.Height) * 0.5f);
                    }

                    float sx = tx + titleSz.Width + gap;
                    using (Pen sep = new Pen(border, Math.Max(1f, (float)_dpi)))
                    {
                        g.DrawLine(sep, sx, y + pillH * 0.28f, sx, y + pillH * 0.72f);
                    }

                    using (SolidBrush sb = new SolidBrush(subFg))
                    {
                        g.DrawString(sub, _headerSubFont, sb, sx + sepW + gap, y + (pillH - subSz.Height) * 0.5f);
                    }
                }
            }

            private void DrawCardOutline(Graphics g, RectangleF cardRect, double alpha)
            {
                float inflate = (float)(1.0 * _dpi);
                RectangleF r = RectangleF.Inflate(cardRect, inflate, inflate);
                using (GraphicsPath path = RoundedRect(r, (float)(3.0 * _dpi)))
                {
                    Color c = _darkMode
                        ? Color.FromArgb((int)(55 * alpha), 255, 255, 255)
                        : Color.FromArgb((int)(65 * alpha), 20, 24, 36);
                    using (Pen p = new Pen(c, Math.Max(1f, (float)_dpi)))
                    {
                        g.DrawPath(p, path);
                    }
                }
            }

            private void DrawHoverGlowRing(Graphics g, RectangleF cardRect, double alpha)
            {
                float gap = (float)(RingGapDip * _dpi);
                float rad = (float)(RingRadiusDip * _dpi);
                RectangleF r = RectangleF.Inflate(cardRect, gap, gap);

                // Multi-pass soft Apple-blue outer glow (#0A84FF).
                float[] widths = new float[] { 14f, 9f, 5.5f, 3.0f };
                int[] alphas = new int[] { 28, 56, 112, 255 };
                for (int i = 0; i < widths.Length; i++)
                {
                    using (GraphicsPath path = RoundedRect(r, rad))
                    using (Pen pen = new Pen(Color.FromArgb((int)(alphas[i] * alpha), 10, 132, 255), (float)(widths[i] * _dpi)))
                    {
                        pen.LineJoin = LineJoin.Round;
                        g.DrawPath(pen, path);
                    }
                }
            }

            private void DrawTitlePill(Graphics g, ExposeItem it, RectangleF cardRect, double alpha, bool hovered)
            {
                string title = it.Title ?? string.Empty;
                float iconSize = (float)(16.0 * _dpi);
                bool hasIcon = it.Icon != null;
                float iconGap = hasIcon ? (float)(7.0 * _dpi) : 0f;
                float padX = (float)(10.0 * _dpi);
                float maxPillW = Math.Max((float)(150.0 * _dpi), cardRect.Width + (float)(16.0 * _dpi));
                float maxTextW = Math.Max((float)(40.0 * _dpi), maxPillW - padX * 2f - (hasIcon ? (iconSize + iconGap) : 0f));

                using (StringFormat fmt = new StringFormat())
                {
                    fmt.FormatFlags = StringFormatFlags.NoWrap;
                    fmt.Trimming = StringTrimming.EllipsisCharacter;
                    fmt.LineAlignment = StringAlignment.Center;

                    SizeF measured = g.MeasureString(title, _titleFont, (int)Math.Ceiling(maxTextW), fmt);
                    float textW = Math.Min(maxTextW, measured.Width + (float)(2.0 * _dpi));
                    float pillW = padX * 2f + (hasIcon ? (iconSize + iconGap) : 0f) + textW;
                    float pillH = (float)(LabelHeightDip * _dpi);
                    float lift = hovered ? (float)(-3.0 * _dpi) : 0f;
                    float x = cardRect.X + (cardRect.Width - pillW) * 0.5f;
                    float y = cardRect.Bottom + (float)(10.0 * _dpi) + lift;

                    // Keep pill inside monitor bounds horizontally.
                    if (x < 8f) x = 8f;
                    if (x + pillW > _monitor.Width - 8f) x = _monitor.Width - 8f - pillW;

                    RectangleF pr = new RectangleF(x, y, pillW, pillH);
                    using (GraphicsPath path = RoundedRect(pr, pillH * 0.5f))
                    {
                        Color bg;
                        Color border;
                        Color fg;
                        if (hovered)
                        {
                            bg = Color.FromArgb((int)(238 * alpha), 10, 132, 255);
                            border = Color.FromArgb((int)(120 * alpha), 255, 255, 255);
                            fg = Color.FromArgb((int)(255 * alpha), 255, 255, 255);
                        }
                        else if (_darkMode)
                        {
                            bg = Color.FromArgb((int)(205 * alpha), 22, 24, 32);
                            border = Color.FromArgb((int)(52 * alpha), 255, 255, 255);
                            fg = Color.FromArgb((int)(242 * alpha), 245, 248, 252);
                        }
                        else
                        {
                            bg = Color.FromArgb((int)(225 * alpha), 250, 251, 254);
                            border = Color.FromArgb((int)(50 * alpha), 16, 20, 30);
                            fg = Color.FromArgb((int)(240 * alpha), 20, 24, 32);
                        }

                        using (SolidBrush br = new SolidBrush(bg)) g.FillPath(br, path);
                        using (Pen pen = new Pen(border, Math.Max(1f, (float)_dpi))) g.DrawPath(pen, path);

                        float cx = x + padX;
                        if (hasIcon)
                        {
                            float iy = y + (pillH - iconSize) * 0.5f;
                            g.DrawImage(it.Icon, cx, iy, iconSize, iconSize);
                            cx += iconSize + iconGap;
                        }

                        using (SolidBrush tb = new SolidBrush(fg))
                        {
                            RectangleF textRect = new RectangleF(cx, y, textW + 2f, pillH);
                            g.DrawString(title, _titleFont, tb, textRect, fmt);
                        }
                    }
                }
            }

            private RectangleF GetCloseButtonRect(RectangleF cardRect)
            {
                float gap = (float)(RingGapDip * _dpi);
                float rad = (float)(RingRadiusDip * _dpi);
                float size = (float)(CloseButtonDiameterDip * _dpi);
                // Center disc cleanly on the outer rounded top-right corner of the hover ring.
                float inset = (float)(rad * (1.0 - Math.Sqrt(0.5)));
                float cx = cardRect.Right + gap - inset;
                float cy = cardRect.Top - gap + inset;
                float half = size * 0.5f;
                float padEdge = (float)(4.0 * _dpi);
                if (cx < half + padEdge) cx = half + padEdge;
                if (cx > _monitor.Width - half - padEdge) cx = _monitor.Width - half - padEdge;
                if (cy < half + padEdge) cy = half + padEdge;
                if (cy > (_monitor.Height - 1) - half - padEdge) cy = (_monitor.Height - 1) - half - padEdge;
                return new RectangleF(cx - half, cy - half, size, size);
            }

            private void DrawCloseButton(Graphics g, RectangleF cardRect, double alpha, bool hot)
            {
                RectangleF r = GetCloseButtonRect(cardRect);
                Color bg = hot
                    ? Color.FromArgb((int)(255 * alpha), 232, 17, 35)
                    : Color.FromArgb((int)(230 * alpha), 32, 34, 42);
                Color border = Color.FromArgb((int)(210 * alpha), 255, 255, 255);

                // Subtle drop shadow under close disc.
                RectangleF sh = new RectangleF(r.X, r.Y + (float)(1.5 * _dpi), r.Width, r.Height);
                using (SolidBrush sb = new SolidBrush(Color.FromArgb((int)(110 * alpha), 0, 0, 0)))
                {
                    g.FillEllipse(sb, sh);
                }

                using (SolidBrush br = new SolidBrush(bg)) g.FillEllipse(br, r);
                using (Pen bp = new Pen(border, Math.Max(1f, (float)(1.25 * _dpi)))) g.DrawEllipse(bp, r);

                // Draw crisp vector x (Segoe UI's glyph sits off-center).
                float pad = r.Width * 0.30f;
                using (Pen xp = new Pen(Color.FromArgb((int)(255 * alpha), 255, 255, 255), Math.Max(1.6f, (float)(2.0 * _dpi))))
                {
                    xp.StartCap = LineCap.Round;
                    xp.EndCap = LineCap.Round;
                    g.DrawLine(xp, r.Left + pad, r.Top + pad, r.Right - pad, r.Bottom - pad);
                    g.DrawLine(xp, r.Right - pad, r.Top + pad, r.Left + pad, r.Bottom - pad);
                }
            }

            private static GraphicsPath RoundedRect(RectangleF r, float radius)
            {
                float d = Math.Min(Math.Min(r.Width, r.Height), radius * 2f);
                if (d < 1f) d = 1f;
                GraphicsPath path = new GraphicsPath();
                path.AddArc(r.Left, r.Top, d, d, 180, 90);
                path.AddArc(r.Right - d, r.Top, d, d, 270, 90);
                path.AddArc(r.Right - d, r.Bottom - d, d, d, 0, 90);
                path.AddArc(r.Left, r.Bottom - d, d, d, 90, 90);
                path.CloseFigure();
                return path;
            }

            private static double SmoothStep(double edge0, double edge1, double x)
            {
                if (edge1 <= edge0) return x >= edge1 ? 1.0 : 0.0;
                double t = (x - edge0) / (edge1 - edge0);
                if (t < 0.0) t = 0.0;
                if (t > 1.0) t = 1.0;
                return t * t * (3.0 - 2.0 * t);
            }

            // ---- Async Hung-Safe Window Icon Loading (WindowScatter pattern) ----

            private void LoadIconsBackground()
            {
                ExposeItem[] snap;
                lock (_itemsLock)
                {
                    snap = _items.ToArray();
                }

                for (int i = 0; i < snap.Length; i++)
                {
                    if (_closing || _stopAnim) return;
                    ExposeItem it = snap[i];
                    if (it.Dead || it.IsBackgroundOnly || it.Icon != null) continue;
                    Bitmap icon = FetchWindowIconSafe(it.Window);
                    if (icon != null)
                    {
                        lock (_itemsLock)
                        {
                            if (_closing || _stopAnim || it.Dead || it.Icon != null)
                            {
                                icon.Dispose();
                                if (_closing || _stopAnim) return;
                            }
                            else
                            {
                                it.Icon = icon;
                            }
                        }
                    }
                }

                _iconsLoaded = true;
                QueueChromeRedraw(true);
            }

            private static Bitmap FetchWindowIconSafe(IntPtr hwnd)
            {
                try
                {
                    IntPtr hIcon = IntPtr.Zero;
                    int[] kinds = new int[] { ExposeNative.ICON_SMALL2, ExposeNative.ICON_SMALL, ExposeNative.ICON_BIG };
                    for (int i = 0; i < kinds.Length; i++)
                    {
                        IntPtr res;
                        // Abort-if-hung (40 ms): a frozen app must never stall the overlay.
                        if (ExposeNative.SendMessageTimeout(hwnd, ExposeNative.WM_GETICON, (IntPtr)kinds[i], IntPtr.Zero, ExposeNative.SMTO_ABORTIFHUNG, 40, out res) != IntPtr.Zero
                            && res != IntPtr.Zero)
                        {
                            hIcon = res;
                            break;
                        }
                    }
                    if (hIcon == IntPtr.Zero) hIcon = ExposeNative.GetClassLongPtr(hwnd, ExposeNative.GCLP_HICONSM);
                    if (hIcon == IntPtr.Zero) hIcon = ExposeNative.GetClassLongPtr(hwnd, ExposeNative.GCLP_HICON);
                    if (hIcon == IntPtr.Zero) return null;

                    using (Icon ic = Icon.FromHandle(hIcon))
                    {
                        return ic.ToBitmap();
                    }
                }
                catch
                {
                    return null;
                }
            }

            // ---- Hit Testing & Mouse / Keyboard Input ----

            private RectangleF GetTitlePillHitRect(RectangleF cardRect)
            {
                float pillW = Math.Max((float)(150.0 * _dpi), cardRect.Width + (float)(16.0 * _dpi));
                if (pillW > _monitor.Width - 16f) pillW = Math.Max(40f, _monitor.Width - 16f);
                float x = cardRect.X + (cardRect.Width - pillW) * 0.5f;
                if (x < 8f) x = 8f;
                if (x + pillW > _monitor.Width - 8f) x = _monitor.Width - 8f - pillW;
                float y = cardRect.Bottom;
                float h = (float)((12.0 + LabelHeightDip) * _dpi);
                return new RectangleF(x, y, pillW, h);
            }

            private int HitTestItem(Point pt, out bool hitClose, out IntPtr hitHwnd)
            {
                hitClose = false;
                hitHwnd = IntPtr.Zero;
                double vp = VisualProgress(_prog);
                int hoverIdx = _hoverIndex;
                lock (_itemsLock)
                {
                    // Check hovered card's close button first (it sits outside the card corner).
                    if (hoverIdx >= 0 && hoverIdx < _items.Count && !_driven && _goal >= 0.99 && _prog >= 0.95)
                    {
                        ExposeItem hIt = _items[hoverIdx];
                        if (!hIt.Dead && !hIt.IsBackgroundOnly)
                        {
                            RectangleF cb = GetCloseButtonRect(InterpolateRect(hIt, vp));
                            cb.Inflate((float)(4.0 * _dpi), (float)(4.0 * _dpi));
                            if (cb.Contains(pt))
                            {
                                hitClose = true;
                                hitHwnd = hIt.Window;
                                return hoverIdx;
                            }
                        }
                    }

                    // Primary pass: exact card thumbnail rects (front-to-back).
                    for (int i = _items.Count - 1; i >= 0; i--)
                    {
                        ExposeItem it = _items[i];
                        if (it.Dead || it.IsBackgroundOnly) continue;
                        if (InterpolateRect(it, vp).Contains(pt))
                        {
                            hitHwnd = it.Window;
                            return i;
                        }
                    }

                    // Secondary pass: title-pill band underneath each card when labels are visible.
                    if (vp >= 0.50)
                    {
                        for (int i = _items.Count - 1; i >= 0; i--)
                        {
                            ExposeItem it = _items[i];
                            if (it.Dead || it.IsBackgroundOnly) continue;
                            if (GetTitlePillHitRect(InterpolateRect(it, vp)).Contains(pt))
                            {
                                hitHwnd = it.Window;
                                return i;
                            }
                        }
                    }
                }
                return -1;
            }

            private void RefreshHoverFromCursor()
            {
                if (_closing || _driven || _goal < 0.99 || _prog < 0.95) return;
                ExposeNative.POINT cur;
                if (!ExposeNative.GetCursorPos(out cur)) return;
                int rx = cur.x - _monitor.Left;
                int ry = cur.y - _monitor.Top;
                if (rx < 0 || ry < 0 || rx >= _monitor.Width || ry >= (_monitor.Height - 1))
                {
                    if (_hoverIndex != -1 || _hoverClose || GetHoverWindow() != IntPtr.Zero)
                    {
                        ClearHoverState();
                        if (_hostForm != null && !_hostForm.IsDisposed)
                        {
                            _hostForm.Cursor = Cursors.Default;
                        }
                        RenderChromeIfNeeded(false);
                    }
                    return;
                }
                OnHostMouseMove(new Point(rx, ry));
            }

            internal void OnHostMouseMove(Point pt)
            {
                if (_closing || _driven || _goal < 0.99 || _prog < 0.95) return;
                bool closeHit;
                IntPtr hitHwnd;
                int hit = HitTestItem(pt, out closeHit, out hitHwnd);
                if (hit != _hoverIndex || closeHit != _hoverClose || hitHwnd != GetHoverWindow())
                {
                    _hoverIndex = hit;
                    SetHoverWindow(hitHwnd);
                    _hoverClose = closeHit;
                    if (_hostForm != null && !_hostForm.IsDisposed)
                    {
                        _hostForm.Cursor = hit >= 0 ? Cursors.Hand : Cursors.Default;
                    }
                    RenderChromeIfNeeded(false);
                }
            }

            internal void OnHostMouseUp(MouseEventArgs e)
            {
                // Ignore button releases while a drag gesture is still driving progress.
                if (_closing || _driven) return;

                bool closeHit;
                IntPtr hitHwnd;
                int hit = HitTestItem(e.Location, out closeHit, out hitHwnd);

                // Hover x button or Middle-Click closes the targeted window and reflows!
                if (hit >= 0 && ((e.Button == MouseButtons.Left && closeHit) || e.Button == MouseButtons.Middle))
                {
                    CloseItemAt(hit);
                    return;
                }

                // Right-click or empty backdrop click smoothly dismisses without changing focus.
                if (e.Button == MouseButtons.Right || hit < 0 || hitHwnd == IntPtr.Zero)
                {
                    Settle(false, 0.0, false);
                    return;
                }

                // Left-click selects window, raises its thumbnail on top, and flies home.
                if (e.Button == MouseButtons.Left)
                {
                    SelectWindowAndDismiss(hitHwnd, "click");
                }
            }

            private void CloseItemAt(int index)
            {
                IntPtr targetHwnd = IntPtr.Zero;
                // New P1-4a fix: mark victim.Dead and ReleaseItem(victim) inside
                // _itemsLock so LoadIconsBackground cannot race and leak a Bitmap.
                lock (_itemsLock)
                {
                    if (index < 0 || index >= _items.Count) return;
                    ExposeItem victim = _items[index];
                    _items.RemoveAt(index);
                    if (victim == null) return;
                    targetHwnd = victim.Window;
                    victim.Dead = true;
                    ReleaseItem(victim);
                }
                ExposeNative.PostMessage(targetHwnd, ExposeNative.WM_CLOSE, IntPtr.Zero, IntPtr.Zero);

                if (ActiveItemCount == 0)
                {
                    _restoreFocus = false;
                    Settle(false, 0.0, false);
                    return;
                }

                ClearHoverState();
                ComputeLayout();
                ApplyDwmFrame(_prog);
                RenderChromeIfNeeded(true);
            }

            private void SelectWindowAndDismiss(IntPtr hwnd, string source)
            {
                if (_closing || hwnd == IntPtr.Zero) return;
                if (!PromoteWindowToForefront(hwnd, source))
                {
                    return;
                }
                Settle(false, 0.0, false);
            }

            internal void OnHostKeyDown(Keys keyData)
            {
                if (_closing) return;
                if (keyData == Keys.Escape)
                {
                    Settle(false, 0.0, false);
                }
                else if (keyData == Keys.Enter && !_driven)
                {
                    IntPtr hw = GetHoverWindow();
                    if (hw != IntPtr.Zero)
                    {
                        SelectWindowAndDismiss(hw, "enter");
                    }
                }
            }

            internal void OnHostDeactivate()
            {
                if (_initializing || _closing || _driven || IsClosingWithPick() || _hostForm == null || !_hostForm.IsHandleCreated) return;
                if (unchecked(Environment.TickCount - _openedTick) < 400) return;
                _owner.PostToUi(delegate
                {
                    if (_initializing || _closing || _driven || IsClosingWithPick()) return;
                    if (unchecked(Environment.TickCount - _openedTick) < 400) return;
                    IntPtr fg = ExposeNative.GetForegroundWindow();
                    if (fg == IntPtr.Zero || OwnsHandle(fg)) return;
                    _owner.Log(string.Format("ExposeOverlay: closing on deactivate (fg=0x{0:X})", fg.ToInt64()));
                    _restoreFocus = false;
                    FinishClose();
                });
            }

            internal void PaintHostBackground(Graphics g)
            {
                if (_blurredBg != null)
                {
                    if (_blurredBg.Width == _monitor.Width && _blurredBg.Height == (_monitor.Height - 1))
                    {
                        g.DrawImageUnscaled(_blurredBg, 0, 0);
                    }
                    else
                    {
                        g.InterpolationMode = InterpolationMode.Bilinear;
                        g.DrawImage(_blurredBg, 0, 0, _monitor.Width, _monitor.Height - 1);
                    }
                }
                else
                {
                    Color bg = _darkMode ? Color.FromArgb(12, 15, 22) : Color.FromArgb(221, 226, 236);
                    g.Clear(bg);
                }
            }

            // ---- Clean Teardown (zero stuck overlays, zero bare-backdrop flash) ----

            private void FinishClose()
            {
                if (_closing) return;
                _closing = true;
                _stopAnim = true;
                // P0-4 fix: detach from owner BEFORE CleanupResources() disposes _animWake
                // so concurrent WH_MOUSE_LL Drive() calls never invoke WakeAnim() on a
                // disposed ManualResetEventSlim.
                _owner.OnSessionClosed(this);
                lock (_driveLock)
                {
                    try { _animWake.Set(); } catch (ObjectDisposedException) { }
                }

                // Stop watchdog and join _animThread BEFORE changing host alpha or
                // unregistering thumbnails so _animThread can never overwrite alpha back to 255.
                StopWatchdogAndJoinAnim();

                // Hide chrome instantly so pills never linger during dissolve.
                if (_chromeForm != null && !_chromeForm.IsDisposed)
                {
                    try { _chromeForm.Hide(); } catch { }
                }

                // Immediate abort (e.g. OnHostDeactivate when another app stole focus far from p=0):
                // drop alpha immediately without flashing p=0.0 thumbnails over the new foreground app.
                bool immediateDeactivateAbort = !_restoreFocus && _prog > 0.05;

                IntPtr picked;
                lock (_dwmLock)
                {
                    picked = _pickedWindow;
                }
                IntPtr fgBefore = ExposeNative.GetForegroundWindow();
                IntPtr focusTarget = picked != IntPtr.Zero
                    ? picked
                    : (_restoreFocus ? _previousFg : IntPtr.Zero);
                bool promotedBeforeFade = false;

                if (!immediateDeactivateAbort)
                {
                    // 1) Present exact p = 0.0 frame at full opacity (255) and flush DWM so
                    //    every window aligns 1:1 with its live desktop position before dissolving.
                    //    Feature A: at p = 0.0 the blurred curtain sits at alpha 255, matching the
                    //    real Acrylic taskbar underneath, so it dissolves seamlessly with the host.
                    lock (_dwmLock)
                    {
                        if (_hostHwnd != IntPtr.Zero)
                        {
                            try
                            {
                                _prog = 0.0;
                                _velocity = 0.0;
                                ApplyDwmFrameLocked(0.0, true);
                                ExposeNative.DwmFlush();
                            }
                            catch
                            {
                            }
                        }
                    }

                    // 2) Promote focus underneath the still-opaque HWND_TOPMOST overlay and flush DWM
                    //    for both picked closes and cancel-closes so active titlebar/Z-order settles
                    //    invisibly before the dissolve begins.
                    if (focusTarget != IntPtr.Zero && ExposeNative.IsWindow(focusTarget))
                    {
                        if (picked != IntPtr.Zero)
                        {
                            promotedBeforeFade = ForceForeground(focusTarget, true);
                            try { ExposeNative.DwmFlush(); } catch { }
                        }
                        else if (_restoreFocus && !ExposeNative.IsIconic(focusTarget))
                        {
                            if (ExposeNative.GetForegroundWindow() != focusTarget)
                            {
                                promotedBeforeFade = ForceForeground(focusTarget, true);
                                try { ExposeNative.DwmFlush(); } catch { }
                            }
                            else
                            {
                                promotedBeforeFade = true;
                            }
                        }
                    }

                    // 3) Brief stationary 3-step dissolve at exact p = 0.0 (255 -> 160 -> 64 -> 0)
                    //    so even subtle DWM drop shadow and acrylic taskbar tint crossfade smoothly
                    //    with zero spatial shift or moving ghost.
                    lock (_dwmLock)
                    {
                        if (_hostHwnd != IntPtr.Zero)
                        {
                            byte[] dissolveSteps = new byte[] { 160, 64, 0 };
                            for (int si = 0; si < dissolveSteps.Length; si++)
                            {
                                try
                                {
                                    _lastHostAlpha = dissolveSteps[si];
                                    ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, dissolveSteps[si], ExposeNative.LWA_ALPHA);
                                    // Feature A: crossfade the blurred taskbar curtain with the host.
                                    if (_hasTbCurtain && _tbCurtainHwnd != IntPtr.Zero && !_tbCurtainSuppressed)
                                    {
                                        ExposeNative.SetLayeredWindowAttributes(_tbCurtainHwnd, 0, dissolveSteps[si], ExposeNative.LWA_ALPHA);
                                        _lastTbAlpha = dissolveSteps[si];
                                    }
                                    ExposeNative.DwmFlush();
                                }
                                catch
                                {
                                }
                            }
                        }
                    }
                }
                else
                {
                    lock (_dwmLock)
                    {
                        if (_hostHwnd != IntPtr.Zero)
                        {
                            try
                            {
                                _lastHostAlpha = 0;
                                ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, 0, ExposeNative.LWA_ALPHA);
                                // Feature A: immediate abort -> hide the curtain instantly.
                                if (_hasTbCurtain && _tbCurtainHwnd != IntPtr.Zero)
                                {
                                    ExposeNative.SetLayeredWindowAttributes(_tbCurtainHwnd, 0, 0, ExposeNative.LWA_ALPHA);
                                    _lastTbAlpha = 0;
                                }
                                ExposeNative.DwmFlush();
                            }
                            catch
                            {
                            }
                        }
                    }
                }

                CleanupResources();

                // Restore focus cleanly if not already promoted above.
                if (focusTarget != IntPtr.Zero && ExposeNative.IsWindow(focusTarget))
                {
                    if (picked != IntPtr.Zero)
                    {
                        if (!promotedBeforeFade || ExposeNative.GetForegroundWindow() != focusTarget)
                        {
                            ForceForeground(focusTarget, true);
                        }
                    }
                    else if (_restoreFocus && !ExposeNative.IsIconic(focusTarget) && ExposeNative.GetForegroundWindow() != focusTarget)
                    {
                        ForceForeground(focusTarget, true);
                    }
                }

                if (picked != IntPtr.Zero)
                {
                    IntPtr fgAfter = ExposeNative.GetForegroundWindow();
                    _owner.Log(string.Format(
                        "ExposeOverlay: FinishClose picked=0x{0:X} fgBefore=0x{1:X} fgAfter=0x{2:X} ok={3}",
                        picked.ToInt64(),
                        fgBefore.ToInt64(),
                        fgAfter.ToInt64(),
                        fgAfter == picked));
                }
            }

            public void ForceCloseImmediate()
            {
                if (_closing) return;
                _closing = true;
                _stopAnim = true;
                _owner.OnSessionClosed(this);
                lock (_driveLock)
                {
                    try { _animWake.Set(); } catch (ObjectDisposedException) { }
                }
                CleanupResources();
            }

            private void StopWatchdogAndJoinAnim()
            {
                if (_watchdog != null)
                {
                    try
                    {
                        _watchdog.Stop();
                        _watchdog.Dispose();
                    }
                    catch { }
                    _watchdog = null;
                }

                Thread t = _animThread;
                _animThread = null;
                if (t != null && t != Thread.CurrentThread && t.IsAlive)
                {
                    t.Join(400);
                }
            }

            private void CleanupResources()
            {
                StopWatchdogAndJoinAnim();

                lock (_dwmLock)
                {
                    // Feature A: tear down the blurred taskbar curtain window and its GDI objects.
                    if (_tbCurtainForm != null)
                    {
                        try
                        {
                            _tbCurtainForm.Hide();
                            _tbCurtainForm.Close();
                            _tbCurtainForm.Dispose();
                        }
                        catch { }
                        _tbCurtainForm = null;
                    }
                    if (_tbCurtainDc != IntPtr.Zero)
                    {
                        if (_tbCurtainOldBmp != IntPtr.Zero)
                        {
                            try { ExposeNative.SelectObject(_tbCurtainDc, _tbCurtainOldBmp); } catch { }
                            _tbCurtainOldBmp = IntPtr.Zero;
                        }
                        if (_tbCurtainBmp != IntPtr.Zero)
                        {
                            try { ExposeNative.DeleteObject(_tbCurtainBmp); } catch { }
                            _tbCurtainBmp = IntPtr.Zero;
                        }
                        try { ExposeNative.DeleteDC(_tbCurtainDc); } catch { }
                        _tbCurtainDc = IntPtr.Zero;
                    }
                    _tbCurtainHwnd = IntPtr.Zero;
                    _hasTbCurtain = false;
                    _tbCurtainSuppressed = false;
                    _lastTbAlpha = -1;
                    _lastTbOffX = int.MinValue;
                    _lastTbOffY = int.MinValue;

                    if (_taskbarThumb != IntPtr.Zero)
                    {
                        try { ExposeNative.DwmUnregisterThumbnail(_taskbarThumb); } catch { }
                        _taskbarThumb = IntPtr.Zero;
                    }
                    _hasTaskbarThumb = false;
                    _taskbarHwnd = IntPtr.Zero;

                    if (_desktopThumb != IntPtr.Zero)
                    {
                        try { ExposeNative.DwmUnregisterThumbnail(_desktopThumb); } catch { }
                        _desktopThumb = IntPtr.Zero;
                        _hasDesktopThumb = false;
                    }
                }

                lock (_itemsLock)
                {
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ReleaseItem(_items[i]);
                    }
                    _items.Clear();
                }

                if (_chromeForm != null)
                {
                    try
                    {
                        _chromeForm.Hide();
                        _chromeForm.Close();
                        _chromeForm.Dispose();
                    }
                    catch { }
                    _chromeForm = null;
                    _chromeHwnd = IntPtr.Zero;
                }

                if (_hostForm != null)
                {
                    try
                    {
                        _hostForm.Hide();
                        _hostForm.Close();
                        _hostForm.Dispose();
                    }
                    catch { }
                    _hostForm = null;
                    _hostHwnd = IntPtr.Zero;
                }

                _headerFont.Dispose();
                _headerSubFont.Dispose();
                _titleFont.Dispose();
                if (_blurredBg != null)
                {
                    try { _blurredBg.Dispose(); } catch { }
                    _blurredBg = null;
                }
                lock (_driveLock)
                {
                    try { _animWake.Dispose(); } catch { }
                }
            }

            private static void ReleaseItem(ExposeItem it)
            {
                if (it.Thumb != IntPtr.Zero)
                {
                    try { ExposeNative.DwmUnregisterThumbnail(it.Thumb); } catch { }
                    it.Thumb = IntPtr.Zero;
                }
                if (it.Icon != null)
                {
                    try { it.Icon.Dispose(); } catch { }
                    it.Icon = null;
                }
            }

            private static bool ForceForeground(IntPtr hwnd, bool raiseZOrder)
            {
                try
                {
                    if (hwnd == IntPtr.Zero || !ExposeNative.IsWindow(hwnd))
                    {
                        return false;
                    }
                    if (ExposeNative.IsIconic(hwnd))
                    {
                        ExposeNative.ShowWindow(hwnd, ExposeNative.SW_RESTORE);
                    }

                    // Attempt 1: clean zero-synthetic-key activation.
                    if (TryActivateWindow(hwnd, raiseZOrder, false))
                    {
                        return true;
                    }

                    // Attempt 2: defeat Windows 11 Foreground Lock when Mission Control was
                    // opened/closed via Raw Input 3-finger swipe without clicking _hostForm.
                    // Hold VK_MENU down with unassigned mask key 0xE8 tapped so releasing
                    // VK_MENU in finally never triggers SC_KEYMENU on the target window.
                    bool altAlreadyDown = (ExposeNative.GetAsyncKeyState(ExposeNative.VK_MENU) & 0x8000) != 0;
                    bool pressedAlt = false;
                    if (!altAlreadyDown)
                    {
                        pressedAlt = SendMaskedAltDown();
                    }
                    try
                    {
                        if (TryActivateWindow(hwnd, raiseZOrder, true))
                        {
                            return true;
                        }
                    }
                    finally
                    {
                        if (pressedAlt)
                        {
                            SendAltUp();
                        }
                    }

                    return ExposeNative.GetForegroundWindow() == hwnd;
                }
                catch
                {
                    return false;
                }
            }

            private static bool TryActivateWindow(IntPtr hwnd, bool raiseZOrder, bool allowSwitchFallback)
            {
                uint targetPid = 0;
                uint targetThread = ExposeNative.GetWindowThreadProcessId(hwnd, out targetPid);
                IntPtr fg = ExposeNative.GetForegroundWindow();
                uint fgPid = 0;
                uint fgThread = fg != IntPtr.Zero ? ExposeNative.GetWindowThreadProcessId(fg, out fgPid) : 0;
                uint ourThread = ExposeNative.GetCurrentThreadId();

                if (targetPid != 0)
                {
                    ExposeNative.AllowSetForegroundWindow(targetPid);
                }
                ExposeNative.AllowSetForegroundWindow(ExposeNative.ASFW_ANY);

                bool attachedFg = false;
                bool attachedTarget = false;
                if (fgThread != 0 && fgThread != ourThread)
                {
                    attachedFg = ExposeNative.AttachThreadInput(ourThread, fgThread, true);
                }
                if (targetThread != 0 && targetThread != ourThread && targetThread != fgThread)
                {
                    attachedTarget = ExposeNative.AttachThreadInput(ourThread, targetThread, true);
                }

                try
                {
                    if (raiseZOrder)
                    {
                        ExposeNative.SetWindowPos(
                            hwnd,
                            ExposeNative.HWND_TOP,
                            0,
                            0,
                            0,
                            0,
                            ExposeNative.SWP_NOMOVE | ExposeNative.SWP_NOSIZE | ExposeNative.SWP_SHOWWINDOW);
                    }
                    ExposeNative.BringWindowToTop(hwnd);
                    ExposeNative.SetForegroundWindow(hwnd);

                    if (ExposeNative.GetForegroundWindow() == hwnd)
                    {
                        return true;
                    }

                    if (allowSwitchFallback)
                    {
                        ExposeNative.SwitchToThisWindow(hwnd, true);
                        if (ExposeNative.GetForegroundWindow() == hwnd)
                        {
                            return true;
                        }
                    }
                }
                finally
                {
                    if (attachedTarget)
                    {
                        ExposeNative.AttachThreadInput(ourThread, targetThread, false);
                    }
                    if (attachedFg)
                    {
                        ExposeNative.AttachThreadInput(ourThread, fgThread, false);
                    }
                }

                return ExposeNative.GetForegroundWindow() == hwnd;
            }

            private static bool SendMaskedAltDown()
            {
                int cbSize = Marshal.SizeOf(typeof(ExposeNative.INPUT));
                ExposeNative.INPUT[] down = new ExposeNative.INPUT[3];

                down[0].type = ExposeNative.INPUT_KEYBOARD;
                down[0].u.ki.wVk = ExposeNative.VK_MENU;
                down[0].u.ki.wScan = 0;
                down[0].u.ki.dwFlags = 0;

                // Unassigned VK 0xE8 suppresses SC_KEYMENU when VK_MENU is released.
                down[1].type = ExposeNative.INPUT_KEYBOARD;
                down[1].u.ki.wVk = ExposeNative.VK_MENU_MASK;
                down[1].u.ki.wScan = 0;
                down[1].u.ki.dwFlags = 0;

                down[2].type = ExposeNative.INPUT_KEYBOARD;
                down[2].u.ki.wVk = ExposeNative.VK_MENU_MASK;
                down[2].u.ki.wScan = 0;
                down[2].u.ki.dwFlags = ExposeNative.KEYEVENTF_KEYUP;

                uint sent = ExposeNative.SendInput((uint)down.Length, down, cbSize);
                return sent > 0;
            }

            private static void SendAltUp()
            {
                int cbSize = Marshal.SizeOf(typeof(ExposeNative.INPUT));
                ExposeNative.INPUT[] up = new ExposeNative.INPUT[1];
                up[0].type = ExposeNative.INPUT_KEYBOARD;
                up[0].u.ki.wVk = ExposeNative.VK_MENU;
                up[0].u.ki.wScan = 0;
                up[0].u.ki.dwFlags = ExposeNative.KEYEVENTF_KEYUP;
                ExposeNative.SendInput(1, up, cbSize);
            }
        }

        // ---- Host Form (Hosts DWM Thumbnails + Input) ----

        private sealed class ExposeHostForm : Form
        {
            private readonly OverlaySession _session;

            public ExposeHostForm(OverlaySession session)
            {
                _session = session;
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                TopMost = true;
                KeyPreview = true;
                DoubleBuffered = true;
                Text = session.OwnerAppTitle + " Mission Control";
            }

            protected override CreateParams CreateParams
            {
                get
                {
                    CreateParams cp = base.CreateParams;
                    cp.ExStyle |= ExposeNative.WS_EX_LAYERED | ExposeNative.WS_EX_TOOLWINDOW;
                    return cp;
                }
            }

            protected override void OnPaintBackground(PaintEventArgs e)
            {
                _session.PaintHostBackground(e.Graphics);
            }

            protected override void OnMouseMove(MouseEventArgs e)
            {
                base.OnMouseMove(e);
                _session.OnHostMouseMove(e.Location);
            }

            protected override void OnMouseUp(MouseEventArgs e)
            {
                base.OnMouseUp(e);
                _session.OnHostMouseUp(e);
            }

            protected override bool ProcessCmdKey(ref Message msg, Keys keyData)
            {
                if (keyData == Keys.Escape || keyData == Keys.Enter)
                {
                    _session.OnHostKeyDown(keyData);
                    return true;
                }
                return base.ProcessCmdKey(ref msg, keyData);
            }

            protected override void OnDeactivate(EventArgs e)
            {
                base.OnDeactivate(e);
                _session.OnHostDeactivate();
            }
        }

        // ---- Owned Transparent Chrome Form (Renders Above DWM Thumbnails) ----

        private sealed class ExposeChromeForm : Form
        {
            private readonly int _width;
            private readonly int _height;
            private IntPtr _memDc;
            private IntPtr _dib;
            private IntPtr _oldObj;
            private Bitmap _bitmap;

            public ExposeChromeForm(int left, int top, int width, int height, string appTitle)
            {
                _width = Math.Max(1, width);
                _height = Math.Max(1, height);
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                TopMost = true;
                Text = (string.IsNullOrEmpty(appTitle) ? "WinExposeOverlay" : appTitle) + " Mission Control Chrome";
                Bounds = new Rectangle(left, top, _width, _height);
                CreateDibSurface();
            }

            protected override CreateParams CreateParams
            {
                get
                {
                    CreateParams cp = base.CreateParams;
                    cp.ExStyle |= ExposeNative.WS_EX_LAYERED
                        | ExposeNative.WS_EX_TRANSPARENT
                        | ExposeNative.WS_EX_NOACTIVATE
                        | ExposeNative.WS_EX_TOOLWINDOW;
                    return cp;
                }
            }

            protected override bool ShowWithoutActivation
            {
                get { return true; }
            }

            private void CreateDibSurface()
            {
                ExposeNative.BITMAPINFOHEADER bmi = new ExposeNative.BITMAPINFOHEADER();
                bmi.biSize = Marshal.SizeOf(typeof(ExposeNative.BITMAPINFOHEADER));
                bmi.biWidth = _width;
                bmi.biHeight = -_height; // top-down
                bmi.biPlanes = 1;
                bmi.biBitCount = 32;
                bmi.biCompression = 0;

                IntPtr bits;
                _dib = ExposeNative.CreateDIBSection(IntPtr.Zero, ref bmi, 0, out bits, IntPtr.Zero, 0);
                if (_dib == IntPtr.Zero || bits == IntPtr.Zero) return;

                _memDc = ExposeNative.CreateCompatibleDC(IntPtr.Zero);
                if (_memDc == IntPtr.Zero)
                {
                    ExposeNative.DeleteObject(_dib);
                    _dib = IntPtr.Zero;
                    return;
                }

                _oldObj = ExposeNative.SelectObject(_memDc, _dib);
                _bitmap = new Bitmap(_width, _height, _width * 4, PixelFormat.Format32bppPArgb, bits);
            }

            public Graphics BeginFrame()
            {
                if (_bitmap == null) return null;
                Graphics g = Graphics.FromImage(_bitmap);
                g.Clear(Color.Transparent);
                return g;
            }

            public void PresentFrame(int x, int y, byte opacity)
            {
                if (_memDc == IntPtr.Zero || !IsHandleCreated) return;
                ExposeNative.SIZE sz = new ExposeNative.SIZE { cx = _width, cy = _height };
                ExposeNative.POINT srcPt = new ExposeNative.POINT { x = 0, y = 0 };
                ExposeNative.POINT dstPt = new ExposeNative.POINT { x = x, y = y };
                ExposeNative.BLENDFUNCTION blend = new ExposeNative.BLENDFUNCTION
                {
                    BlendOp = 0,
                    BlendFlags = 0,
                    SourceConstantAlpha = opacity,
                    AlphaFormat = 1
                };
                ExposeNative.UpdateLayeredWindow(Handle, IntPtr.Zero, ref dstPt, ref sz, _memDc, ref srcPt, 0, ref blend, ExposeNative.ULW_ALPHA);
            }

            protected override void Dispose(bool disposing)
            {
                if (_bitmap != null)
                {
                    _bitmap.Dispose();
                    _bitmap = null;
                }
                if (_memDc != IntPtr.Zero)
                {
                    if (_oldObj != IntPtr.Zero)
                    {
                        ExposeNative.SelectObject(_memDc, _oldObj);
                        _oldObj = IntPtr.Zero;
                    }
                    ExposeNative.DeleteDC(_memDc);
                    _memDc = IntPtr.Zero;
                }
                if (_dib != IntPtr.Zero)
                {
                    ExposeNative.DeleteObject(_dib);
                    _dib = IntPtr.Zero;
                }
                base.Dispose(disposing);
            }
        }

        // ---- Owned Blurred Taskbar Curtain (Feature A, v2.1.4) ----

        // Tiny borderless layered window that paints the real composited (Acrylic) taskbar
        // strip captured via BitBlt, so the taskbar blur is preserved and slides out smoothly
        // instead of being stripped the instant DwmRegisterThumbnail targets Shell_TrayWnd.
        private sealed class TbCurtainForm : Form
        {
            private readonly OverlaySession _session;

            public TbCurtainForm(OverlaySession session, int width, int height)
            {
                _session = session;
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                TopMost = true;
                DoubleBuffered = true;
                Text = session.OwnerAppTitle + " Taskbar Curtain";
                ClientSize = new Size(Math.Max(1, width), Math.Max(1, height));
            }

            protected override CreateParams CreateParams
            {
                get
                {
                    CreateParams cp = base.CreateParams;
                    cp.ExStyle |= ExposeNative.WS_EX_TOPMOST
                        | ExposeNative.WS_EX_TOOLWINDOW
                        | ExposeNative.WS_EX_NOACTIVATE
                        | ExposeNative.WS_EX_LAYERED
                        | ExposeNative.WS_EX_TRANSPARENT;
                    return cp;
                }
            }

            protected override bool ShowWithoutActivation
            {
                get { return true; }
            }

            protected override void OnPaintBackground(PaintEventArgs e)
            {
                // Suppress default erase so the BitBlt in OnPaint never flickers.
            }

            protected override void OnPaint(PaintEventArgs e)
            {
                IntPtr destDc = e.Graphics.GetHdc();
                try
                {
                    _session.PaintTbCurtain(destDc);
                }
                finally
                {
                    e.Graphics.ReleaseHdc(destDc);
                }
            }
        }

        // ---- Self-Contained Win32 / DWM / GDI P/Invokes ----

        private static class ExposeNative
        {
            public const int GWL_EXSTYLE = -20;
            public const int WS_EX_TRANSPARENT = 0x00000020;
            public const int WS_EX_TOOLWINDOW = 0x00000080;
            public const int WS_EX_APPWINDOW = 0x00040000;
            public const int WS_EX_TOPMOST = 0x00000008;
            public const int WS_EX_LAYERED = 0x00080000;
            public const int WS_EX_NOACTIVATE = 0x08000000;

            public const uint LWA_ALPHA = 2;
            public const uint ULW_ALPHA = 2;

            public const uint GW_OWNER = 4;
            public const int SW_RESTORE = 9;
            public const int SW_SHOWNOACTIVATE = 4;
            public const int SRCCOPY = 0x00CC0020;
            public const int CAPTUREBLT = 0x40000000;
            public const uint SWP_NOSIZE = 0x0001;
            public const uint SWP_NOMOVE = 0x0002;
            public const uint SWP_NOZORDER = 0x0004;
            public const uint SWP_NOACTIVATE = 0x0010;
            public const uint SWP_SHOWWINDOW = 0x0040;
            public const uint SWP_ASYNCWINDOWPOS = 0x4000;
            public static readonly IntPtr HWND_TOP = IntPtr.Zero;
            public static readonly IntPtr HWND_TOPMOST = new IntPtr(-1);

            public const uint ASFW_ANY = 0xFFFFFFFFu;
            public const uint INPUT_KEYBOARD = 1;
            public const uint KEYEVENTF_KEYUP = 0x0002;
            public const ushort VK_MENU = 0x12;
            public const ushort VK_MENU_MASK = 0xE8;

            public const uint MONITOR_DEFAULTTONULL = 0;
            public const uint MONITOR_DEFAULTTONEAREST = 2;
            public const int MDT_EFFECTIVE_DPI = 0;

            public const int DWMWA_EXTENDED_FRAME_BOUNDS = 9;
            public const int DWMWA_CLOAKED = 14;
            public const int DWMWA_WINDOW_CORNER_PREFERENCE = 33;
            public const int DWMWCP_DONOTROUND = 1;

            public const int DWM_TNP_RECTDESTINATION = 0x00000001;
            public const int DWM_TNP_RECTSOURCE = 0x00000002;
            public const int DWM_TNP_OPACITY = 0x00000004;
            public const int DWM_TNP_VISIBLE = 0x00000008;
            public const int DWM_TNP_SOURCECLIENTAREAONLY = 0x00000010;

            public const uint WM_CLOSE = 0x0010;
            public const uint WM_GETICON = 0x007F;
            public const int ICON_SMALL = 0;
            public const int ICON_BIG = 1;
            public const int ICON_SMALL2 = 2;
            public const int GCLP_HICON = -14;
            public const int GCLP_HICONSM = -34;
            public const uint SMTO_ABORTIFHUNG = 0x0002;

            public const uint PROCESS_QUERY_LIMITED_INFORMATION = 0x1000;
            public const uint SPI_GETDESKWALLPAPER = 0x0073;

#pragma warning disable 0649
            [StructLayout(LayoutKind.Sequential)]
            public struct RECT
            {
                public int Left;
                public int Top;
                public int Right;
                public int Bottom;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct POINT
            {
                public int x;
                public int y;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct SIZE
            {
                public int cx;
                public int cy;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct BLENDFUNCTION
            {
                public byte BlendOp;
                public byte BlendFlags;
                public byte SourceConstantAlpha;
                public byte AlphaFormat;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct BITMAPINFOHEADER
            {
                public int biSize;
                public int biWidth;
                public int biHeight;
                public short biPlanes;
                public short biBitCount;
                public int biCompression;
                public int biSizeImage;
                public int biXPelsPerMeter;
                public int biYPelsPerMeter;
                public int biClrUsed;
                public int biClrImportant;
            }

            // P0-3 fix: dwmapi.h wraps DWM_THUMBNAIL_PROPERTIES in <pshpack1.h> (45 bytes total).
            [StructLayout(LayoutKind.Sequential, Pack = 1)]
            public struct DWM_THUMBNAIL_PROPERTIES
            {
                public int dwFlags;
                public RECT rcDestination;
                public RECT rcSource;
                public byte opacity;
                [MarshalAs(UnmanagedType.Bool)]
                public bool fVisible;
                [MarshalAs(UnmanagedType.Bool)]
                public bool fSourceClientAreaOnly;
            }

            [StructLayout(LayoutKind.Sequential, CharSet = CharSet.Unicode)]
            public struct MONITORINFOEX
            {
                public int cbSize;
                public RECT rcMonitor;
                public RECT rcWork;
                public uint dwFlags;
                [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 32)]
                public string szDevice;
            }

            [StructLayout(LayoutKind.Sequential, CharSet = CharSet.Ansi)]
            public struct DEVMODE
            {
                [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 32)]
                public string dmDeviceName;
                public short dmSpecVersion;
                public short dmDriverVersion;
                public short dmSize;
                public short dmDriverExtra;
                public int dmFields;
                public int dmPositionX;
                public int dmPositionY;
                public int dmDisplayOrientation;
                public int dmDisplayFixedOutput;
                public short dmColor;
                public short dmDuplex;
                public short dmYResolution;
                public short dmTTOption;
                public short dmCollate;
                [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 32)]
                public string dmFormName;
                public short dmLogPixels;
                public int dmBitsPerPel;
                public int dmPelsWidth;
                public int dmPelsHeight;
                public int dmDisplayFlags;
                public int dmDisplayFrequency;
                public int dmICMMethod;
                public int dmICMIntent;
                public int dmMediaType;
                public int dmDitherType;
                public int dmReserved1;
                public int dmReserved2;
                public int dmPanningWidth;
                public int dmPanningHeight;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct MOUSEINPUT
            {
                public int dx;
                public int dy;
                public uint mouseData;
                public uint dwFlags;
                public uint time;
                public UIntPtr dwExtraInfo;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct KEYBDINPUT
            {
                public ushort wVk;
                public ushort wScan;
                public uint dwFlags;
                public uint time;
                public UIntPtr dwExtraInfo;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct HARDWAREINPUT
            {
                public uint uMsg;
                public ushort wParamL;
                public ushort wParamH;
            }

            [StructLayout(LayoutKind.Explicit)]
            public struct INPUTUNION
            {
                [FieldOffset(0)]
                public MOUSEINPUT mi;
                [FieldOffset(0)]
                public KEYBDINPUT ki;
                [FieldOffset(0)]
                public HARDWAREINPUT hi;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct INPUT
            {
                public uint type;
                public INPUTUNION u;
            }

#pragma warning restore 0649
            public delegate bool EnumWindowsProc(IntPtr hWnd, IntPtr lParam);

            [DllImport("dwmapi.dll")]
            public static extern int DwmRegisterThumbnail(IntPtr dest, IntPtr src, out IntPtr thumb);

            [DllImport("dwmapi.dll")]
            public static extern int DwmUnregisterThumbnail(IntPtr thumb);

            [DllImport("dwmapi.dll")]
            public static extern int DwmUpdateThumbnailProperties(IntPtr thumb, ref DWM_THUMBNAIL_PROPERTIES props);

            [DllImport("dwmapi.dll")]
            public static extern int DwmQueryThumbnailSourceSize(IntPtr thumb, out SIZE size);

            [DllImport("dwmapi.dll")]
            public static extern int DwmFlush();

            [DllImport("dwmapi.dll", EntryPoint = "DwmGetWindowAttribute")]
            public static extern int DwmGetWindowAttributeInt(IntPtr hwnd, int attr, out int value, int size);

            [DllImport("dwmapi.dll", EntryPoint = "DwmGetWindowAttribute")]
            public static extern int DwmGetWindowAttributeRect(IntPtr hwnd, int attr, out RECT rect, int size);

            [DllImport("dwmapi.dll", EntryPoint = "DwmSetWindowAttribute")]
            public static extern int DwmSetWindowAttributeInt(IntPtr hwnd, int attr, ref int value, int size);

            [DllImport("user32.dll")]
            public static extern bool EnumWindows(EnumWindowsProc lpEnumFunc, IntPtr lParam);

            [DllImport("user32.dll")]
            public static extern bool IsWindow(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool IsWindowVisible(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool IsIconic(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool GetWindowRect(IntPtr hWnd, out RECT lpRect);

            [DllImport("user32.dll")]
            public static extern IntPtr GetWindow(IntPtr hWnd, uint uCmd);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern int GetWindowTextLength(IntPtr hWnd);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern int GetWindowText(IntPtr hWnd, StringBuilder lpString, int nMaxCount);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern int GetClassName(IntPtr hWnd, StringBuilder lpClassName, int nMaxCount);

            [DllImport("user32.dll")]
            public static extern int GetWindowLong(IntPtr hWnd, int nIndex);

            [DllImport("user32.dll")]
            public static extern uint GetWindowThreadProcessId(IntPtr hWnd, out uint lpdwProcessId);

            [DllImport("user32.dll")]
            public static extern IntPtr GetForegroundWindow();

            [DllImport("user32.dll")]
            public static extern bool SetForegroundWindow(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool AllowSetForegroundWindow(uint dwProcessId);

            [DllImport("user32.dll")]
            public static extern void SwitchToThisWindow(IntPtr hWnd, [MarshalAs(UnmanagedType.Bool)] bool fAltTab);

            [DllImport("user32.dll", SetLastError = true)]
            public static extern uint SendInput(uint nInputs, INPUT[] pInputs, int cbSize);

            [DllImport("user32.dll")]
            public static extern short GetAsyncKeyState(int vKey);

            [DllImport("user32.dll")]
            public static extern bool BringWindowToTop(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool ShowWindow(IntPtr hWnd, int nCmdShow);

            [DllImport("user32.dll")]
            public static extern bool SetWindowPos(IntPtr hWnd, IntPtr hWndInsertAfter, int X, int Y, int cx, int cy, uint uFlags);

            [DllImport("user32.dll")]
            public static extern bool AttachThreadInput(uint idAttach, uint idAttachTo, bool fAttach);

            [DllImport("user32.dll")]
            public static extern bool SetLayeredWindowAttributes(IntPtr hwnd, uint crKey, byte bAlpha, uint dwFlags);

            [DllImport("user32.dll")]
            public static extern bool UpdateLayeredWindow(
                IntPtr hwnd,
                IntPtr hdcDst,
                ref POINT pptDst,
                ref SIZE psize,
                IntPtr hdcSrc,
                ref POINT pptSrc,
                uint crKey,
                ref BLENDFUNCTION pblend,
                uint dwFlags);

            [DllImport("user32.dll")]
            public static extern bool GetCursorPos(out POINT lpPoint);

            [DllImport("user32.dll")]
            public static extern IntPtr MonitorFromPoint(POINT pt, uint dwFlags);

            [DllImport("user32.dll")]
            public static extern IntPtr MonitorFromWindow(IntPtr hwnd, uint dwFlags);

            [DllImport("user32.dll", CharSet = CharSet.Unicode, EntryPoint = "GetMonitorInfoW")]
            public static extern bool GetMonitorInfo(IntPtr hMonitor, ref MONITORINFOEX lpmi);

            [DllImport("user32.dll", CharSet = CharSet.Ansi)]
            public static extern bool EnumDisplaySettings(string lpszDeviceName, int iModeNum, ref DEVMODE lpDevMode);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern IntPtr FindWindow(string lpClassName, string lpWindowName);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern IntPtr FindWindowEx(IntPtr hwndParent, IntPtr hwndChildAfter, string lpszClass, string lpszWindow);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern IntPtr SendMessageTimeout(
                IntPtr hWnd,
                uint Msg,
                IntPtr wParam,
                IntPtr lParam,
                uint fuFlags,
                uint uTimeout,
                out IntPtr lpdwResult);

            [DllImport("user32.dll")]
            public static extern bool PostMessage(IntPtr hWnd, uint msg, IntPtr wParam, IntPtr lParam);

            [DllImport("user32.dll", EntryPoint = "GetClassLongPtrW")]
            public static extern IntPtr GetClassLongPtr(IntPtr hWnd, int nIndex);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern bool SystemParametersInfo(uint uiAction, uint uiParam, StringBuilder pvParam, uint fWinIni);

            [DllImport("user32.dll")]
            public static extern uint GetDpiForWindow(IntPtr hwnd);

            [DllImport("shcore.dll")]
            public static extern int GetDpiForMonitor(IntPtr hmonitor, int dpiType, out uint dpiX, out uint dpiY);

            [DllImport("kernel32.dll")]
            public static extern uint GetCurrentThreadId();

            [DllImport("kernel32.dll")]
            public static extern IntPtr OpenProcess(uint dwDesiredAccess, bool bInheritHandle, uint dwProcessId);

            [DllImport("kernel32.dll")]
            public static extern bool CloseHandle(IntPtr hObject);

            [DllImport("kernel32.dll", CharSet = CharSet.Unicode)]
            public static extern bool QueryFullProcessImageName(IntPtr hProcess, int dwFlags, StringBuilder lpExeName, ref int lpdwSize);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateDIBSection(IntPtr hdc, ref BITMAPINFOHEADER pbmi, uint iUsage, out IntPtr ppvBits, IntPtr hSection, uint dwOffset);

            [DllImport("user32.dll")]
            public static extern IntPtr GetDC(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern int ReleaseDC(IntPtr hWnd, IntPtr hDC);

            [DllImport("gdi32.dll")]
            public static extern bool BitBlt(IntPtr hdcDest, int xDest, int yDest, int wDest, int hDest, IntPtr hdcSrc, int xSrc, int ySrc, int rop);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateCompatibleBitmap(IntPtr hdc, int cx, int cy);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateCompatibleDC(IntPtr hdc);

            [DllImport("gdi32.dll")]
            public static extern IntPtr SelectObject(IntPtr hdc, IntPtr h);

            [DllImport("gdi32.dll")]
            public static extern bool DeleteDC(IntPtr hdc);

            [DllImport("gdi32.dll")]
            public static extern bool DeleteObject(IntPtr ho);
        }
    }
}
