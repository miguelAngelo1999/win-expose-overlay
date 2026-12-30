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

        // Lock-free VBlank-predicted drive resampler (64-slot ring). Drive() pushes into it
        // continuously, even before _isOpen becomes true, so the first animation frame already
        // has real position/velocity history and never lurches on open. Owned by ExposeOverlay
        // so a new OverlaySession reads fresh pre-open samples through the shared instance.
        private readonly DriveResampler _resampler = new DriveResampler();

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

        // Off-hot-path taskbar capture cache. Captured once during Prewarm() and refreshed
        // ~500 ms after each session closes, so opening reuses the cached pixels in ~0.1 ms
        // (no blocking CAPTUREBLT on the hot path) whenever the taskbar rect is unchanged and
        // the capture is fresh. Pixels are top-down 32bpp BGRA with alpha already forced to
        // 0xFF, matching the TbCurtainForm DIB layout exactly.
        private readonly object _tbCaptureLock = new object();
        private int[] _tbCapturePixels;
        private int _tbCaptureW;
        private int _tbCaptureH;
        private int _tbCaptureX;
        private int _tbCaptureY;
        private long _tbCaptureTicks;
        private const double TbCaptureMaxAgeMs = 60000.0;

        // Prewarm coalescing: _prewarmRunning gates overlapping Prewarm() calls so they
        // never pile up; _uiWarmDone gates the one-shot UI-thread warmup so GDI+, DWM, and
        // WinForms class init / JIT run exactly once at startup.
        private int _prewarmRunning;
        private int _uiWarmDone;

        // Coalesced post-close taskbar capture refresh timer and session generation counter
        // (guards against stale pre-open captures overwriting the cache after a session starts).
        private readonly object _tbTimerLock = new object();
        private System.Threading.Timer _tbRefreshTimer;
        private long _sessionGen;

        // Persistent reusable WinForms surfaces (owned and touched strictly on the UI thread).
        // Prewarmed during startup WarmUpUiThreadOnce so open/close never pays HWND creation
        // or the 49.3 MB 4K DIBSection allocation on the hot path.
        private ExposeHostForm _pooledHostForm;
        private ExposeChromeForm _pooledChromeForm;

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

        private DriveResampler Resampler
        {
            get { return _resampler; }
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

        // Public, idempotent, fire-and-forget startup warmup. Coalesced via _prewarmRunning
        // so overlapping calls never pile up; no-op while disposed or an overlay is open.
        public void Prewarm()
        {
            if (_disposed || _isOpen)
            {
                return;
            }
            PrewarmBackdropAsync();
        }

        private void PrewarmBackdropAsync()
        {
            if (_disposed || _isOpen)
            {
                return;
            }
            // Coalesce overlapping warmups: only one background pass runs at a time.
            if (Interlocked.CompareExchange(ref _prewarmRunning, 1, 0) != 0)
            {
                return;
            }
            ThreadPool.QueueUserWorkItem(delegate(object state)
            {
                try
                {
                    if (_disposed || _isOpen)
                    {
                        return;
                    }
                    ExposeNative.POINT pt;
                    pt.x = 0;
                    pt.y = 0;
                    ExposeNative.GetCursorPos(out pt);
                    MonitorInfo mon = GetMonitorForPoint(pt);
                    // Prime the desktop WorkerW handle FIRST so we only pre-build the blurred
                    // backdrop bitmap when no live desktop thumbnail is available (otherwise
                    // the desktop thumbnail covers the host opaquely and _blurredBg is never drawn).
                    IntPtr desktopHwnd = GetDesktopWindowHandle();
                    if (desktopHwnd == IntPtr.Zero)
                    {
                        GetOrBuildBackdropBitmap(mon.Width, mon.Height, true, false);
                    }

                    // Capture the composited taskbar strip ahead of time so the first open
                    // reuses it in ~0.1 ms instead of a 40-91 ms blocking CAPTUREBLT.
                    if (!_disposed && !_isOpen)
                    {
                        RefreshTaskbarCaptureCache();
                    }

                    // Once the STA UI thread is ready, post ONE lightweight UI-thread warmup
                    // so GDI+ static init, the font cache, dwmapi.dll, WinForms/User32 window
                    // classes, and ComputeLayout all JIT at startup instead of on first open.
                    if (!_disposed && !_isOpen && EnsureUiReady(2000)
                        && Interlocked.CompareExchange(ref _uiWarmDone, 1, 0) == 0)
                    {
                        PostToUi(new Action(WarmUpUiThreadOnce));
                    }
                }
                catch
                {
                }
                finally
                {
                    Interlocked.Exchange(ref _prewarmRunning, 0);
                }
            });
        }

        // One-shot UI-thread warmup. Runs on the STA UI thread. Every step is wrapped so a
        // failure in one never blocks the others, and nothing is ever shown on screen.
        private void WarmUpUiThreadOnce()
        {
            if (_disposed || _isOpen || _session != null)
            {
                return;
            }
            // 1) Touch GDI+ (static init + font cache + JIT) on a tiny off-screen bitmap.
            try
            {
                using (Bitmap bmp = new Bitmap(16, 16, PixelFormat.Format32bppPArgb))
                using (Graphics g = Graphics.FromImage(bmp))
                using (Font font = new Font("Segoe UI", 9f))
                using (StringFormat sf = new StringFormat())
                using (GraphicsPath path = new GraphicsPath())
                using (LinearGradientBrush brush = new LinearGradientBrush(
                    new Rectangle(0, 0, 16, 16), Color.White, Color.Black, LinearGradientMode.Vertical))
                {
                    g.SmoothingMode = SmoothingMode.AntiAlias;
                    g.TextRenderingHint = TextRenderingHint.AntiAliasGridFit;
                    path.AddRectangle(new Rectangle(0, 0, 16, 16));
                    g.FillPath(brush, path);
                    g.DrawString("Wg", font, Brushes.White, 0f, 0f, sf);
                }
            }
            catch
            {
            }

            // 2) Load dwmapi.dll (DwmIsCompositionEnabled + DwmFlush).
            try
            {
                bool composed;
                ExposeNative.DwmIsCompositionEnabled(out composed);
                ExposeNative.DwmFlush();
            }
            catch
            {
            }

            // 3) Prewarm the persistent reusable ExposeHostForm + ExposeChromeForm (including
            //    the full-screen CreateDIBSection and ULW unmanaged blocks) on the UI thread
            //    with zero visible flash (alpha=0, hidden) so first open skips ~80 ms of
            //    HWND/DIB allocation.
            try
            {
                ExposeNative.POINT pt;
                pt.x = 0;
                pt.y = 0;
                ExposeNative.GetCursorPos(out pt);
                MonitorInfo mon = GetMonitorForPoint(pt);
                int overlayH = Math.Max(1, mon.Height - 1);

                if (_pooledHostForm == null || _pooledHostForm.IsDisposed)
                {
                    ExposeHostForm host = new ExposeHostForm(_appTitle);
                    host.ConfigureForMonitor(mon.Left, mon.Top, mon.Width, overlayH, _appTitle + " Mission Control");
                    IntPtr hostHwnd = host.Handle;
                    ExposeNative.SetLayeredWindowAttributes(hostHwnd, 0, 0, ExposeNative.LWA_ALPHA);
                    _pooledHostForm = host;
                    GC.KeepAlive(hostHwnd);
                }

                if (_pooledChromeForm == null || _pooledChromeForm.IsDisposed
                    || _pooledChromeForm.SurfaceWidth != mon.Width || _pooledChromeForm.SurfaceHeight != overlayH)
                {
                    if (_pooledChromeForm != null)
                    {
                        try { _pooledChromeForm.Dispose(); } catch { }
                    }
                    ExposeChromeForm chrome = new ExposeChromeForm(mon.Left, mon.Top, mon.Width, overlayH, _appTitle);
                    IntPtr chromeHwnd = chrome.Handle;
                    _pooledChromeForm = chrome;
                    GC.KeepAlive(chromeHwnd);
                }
            }
            catch
            {
            }

            // 4) Warm the layout math/JIT with a tiny synthetic single-item input.
            try
            {
                WarmComputeLayout();
            }
            catch
            {
            }
        }

        // OverlaySession.ComputeLayout() is a parameterless instance method that reads the
        // live session state (_items, _monitor, _dpi, fonts, DWM thumbnails) and mutates each
        // item's To rect. Building a real OverlaySession just to warm it would register DWM
        // thumbnails and start the animation thread, which must never happen for a hidden
        // startup warmup. Instead this JITs the same cover-fit packing arithmetic over a
        // synthetic single-item input so the hot floating-point paths are compiled at startup
        // with zero session side effects.
        private static void WarmComputeLayout()
        {
            const int n = 1;
            float dpi = 1.0f;
            float areaW = 1920f;
            float areaH = 1080f;
            float labelReserve = 42f * dpi;
            float[] realW = new float[n];
            float[] realH = new float[n];
            realW[0] = 800f;
            realH[0] = 600f;
            double availArea = (double)areaW * (double)Math.Max(60f, areaH - labelReserve);
            double totalWinArea = (double)realW[0] * (double)realH[0];
            float scale = 0.85f;
            if (totalWinArea > 0.0)
            {
                scale = (float)Math.Sqrt(availArea / totalWinArea) * 0.85f;
            }
            for (int i = 0; i < n; i++)
            {
                float w = Math.Max(1f, realW[i] * scale);
                float h = Math.Max(1f, realH[i] * scale);
                float cover = Math.Max(w / realW[i], h / realH[i]);
                RectangleF probe = new RectangleF(0f, 0f, w * cover, h * cover);
                GC.KeepAlive(probe);
            }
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

            long dispatchTicks = Stopwatch.GetTimestamp();
            bool started = false;
            if (Thread.CurrentThread == _uiThread)
            {
                started = BeginInternal(appOnly, darkMode, true, false, dispatchTicks);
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
                        started = BeginInternal(appOnly, darkMode, true, false, dispatchTicks);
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
            if (_disposed)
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

            // Push into the resampler FIRST, even before _isOpen becomes true, so the first
            // animation frame of a just-opening session already has real position/velocity
            // history (zero open lurch). The push is allocation-free and synchronized via a tiny writer lock.
            _resampler.Push(Stopwatch.GetTimestamp(), clamped);

            if (!_isOpen)
            {
                return;
            }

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

            // Seal Drag #1's resampler tail synchronously on drag release BEFORE posting to
            // the UI thread, so a subsequent drag cannot blend velocity/position across drags.
            _resampler.MarkBoundary();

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
                long nowSeq = Interlocked.Read(ref _driveSeq);
                if (nowSeq > endSeq)
                {
                    // A later Drive() superseded this EndDrag within the same drag. With
                    // the MmfWinBridge two-thread race fixed this must not happen, so surface
                    // it in logs instead of bailing silently.
                    Log(string.Format("ExposeOverlay: EndDrag superseded (endSeq={0} nowSeq={1}), ignoring", endSeq, nowSeq));
                    return;
                }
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

            // Capture and advance the resampler boundary now, before PostToUi, so late
            // teardown never wipes pre-open Drive() samples belonging to a new gesture.
            long closeSeq = _resampler.CurrentSeq;
            _resampler.AdvanceMinValidTo(closeSeq);

            PostToUi(delegate
            {
                OverlaySession s = _session;
                if (s != null && !s.Closing)
                {
                    s.RecordCloseResamplerSeq(closeSeq);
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
            DisposeTbRefreshTimer();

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
            // macOS-grade responsiveness: raise the STA UI thread so marshaled BeginDrag /
            // chrome presents are never preempted by Normal-priority background work.
            try { _uiThread.Priority = ThreadPriority.Highest; } catch { }
            _uiThread.Start();
        }

        private bool EnsureUiReady(int timeoutMs)
        {
            if (_uiReady.IsSet) return true;
            return _uiReady.Wait(timeoutMs);
        }

        // Returns true when the action ran synchronously or was accepted by BeginInvoke,
        // false when it was dropped (no invoker, disposed, or BeginInvoke threw). Callers
        // that coalesce posts rely on this to avoid a stuck in-flight flag.
        private bool PostToUi(Action action)
        {
            Control inv = _invoker;
            if (inv == null || _disposed) return false;
            if (Thread.CurrentThread == _uiThread)
            {
                action();
                return true;
            }
            try
            {
                inv.BeginInvoke(action);
                return true;
            }
            catch
            {
                return false;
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
                DisposeReusableForms();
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

        private void DisposeTbRefreshTimer()
        {
            System.Threading.Timer t = null;
            lock (_tbTimerLock)
            {
                t = _tbRefreshTimer;
                _tbRefreshTimer = null;
            }
            if (t != null)
            {
                try { t.Dispose(); } catch { }
            }
        }

        private void OnTbRefreshTimerCallback(object state)
        {
            try
            {
                if (!_disposed && !_isOpen)
                {
                    RefreshTaskbarCaptureCache();
                }
            }
            catch
            {
            }
        }

        private void ShutdownOnUiThread()
        {
            DisposeTbRefreshTimer();
            ForceCleanupSession();
            DisposeReusableForms();
            DisposeBgCache();
            if (_appContext != null)
            {
                _appContext.ExitThread();
            }
        }

        // UI-thread-only persistent form pool helpers (Phase 3).
        private ExposeHostForm AcquireHostForm(OverlaySession session, int left, int top, int width, int height)
        {
            ExposeHostForm host = _pooledHostForm;
            if (host == null || host.IsDisposed)
            {
                host = new ExposeHostForm(_appTitle);
                _pooledHostForm = host;
            }
            host.AttachSession(session);
            host.ConfigureForMonitor(left, top, width, height, _appTitle + " Mission Control");
            IntPtr forceHandle = host.Handle;
            GC.KeepAlive(forceHandle);
            return host;
        }

        private ExposeChromeForm AcquireChromeForm(int width, int height, int left, int top)
        {
            int w = Math.Max(1, width);
            int h = Math.Max(1, height);
            ExposeChromeForm chrome = _pooledChromeForm;
            if (chrome == null || chrome.IsDisposed || chrome.SurfaceWidth != w || chrome.SurfaceHeight != h)
            {
                if (chrome != null)
                {
                    try { chrome.Dispose(); } catch { }
                }
                chrome = new ExposeChromeForm(left, top, w, h, _appTitle);
                _pooledChromeForm = chrome;
            }
            else
            {
                chrome.SetPositionForReuse(left, top);
            }
            IntPtr forceHandle = chrome.Handle;
            GC.KeepAlive(forceHandle);
            return chrome;
        }

        private void ReleaseReusableForms(ExposeHostForm host, ExposeChromeForm chrome)
        {
            if (chrome != null)
            {
                bool hideOk = false;
                try
                {
                    hideOk = chrome.PrepareForHide();
                    chrome.Hide();
                }
                catch
                {
                }
                if (!hideOk || _disposed)
                {
                    try { chrome.Dispose(); } catch { }
                    if (object.ReferenceEquals(_pooledChromeForm, chrome))
                    {
                        _pooledChromeForm = null;
                    }
                }
            }

            if (host != null)
            {
                try { host.DetachSession(); } catch { }
                try
                {
                    if (!host.IsDisposed && host.IsHandleCreated)
                    {
                        ExposeNative.SetLayeredWindowAttributes(host.Handle, 0, 0, ExposeNative.LWA_ALPHA);
                    }
                }
                catch
                {
                }
                try { host.Hide(); } catch { }
                if (_disposed)
                {
                    try { host.Dispose(); } catch { }
                    if (host == _pooledHostForm)
                    {
                        _pooledHostForm = null;
                    }
                }
            }
        }

        private void DisposeReusableForms()
        {
            ExposeChromeForm chrome = _pooledChromeForm;
            _pooledChromeForm = null;
            if (chrome != null)
            {
                try { chrome.Dispose(); } catch { }
            }

            ExposeHostForm host = _pooledHostForm;
            _pooledHostForm = null;
            if (host != null)
            {
                try { host.Dispose(); } catch { }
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
            return BeginInternal(appOnly, darkMode, startDriven, startOpen, Stopwatch.GetTimestamp());
        }

        private bool BeginInternal(bool appOnly, bool darkMode, bool startDriven, bool startOpen, long dispatchTicks)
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
                    // A newer session is opening: advance only to any closeSeq already
                    // captured by the closing session so incoming pre-open Drive()
                    // samples for the new session are preserved.
                    _session.ForceCloseImmediate(false);
                    _session = null;
                }
            }
            Interlocked.Increment(ref _sessionGen);

            OverlaySession session = null;
            try
            {
                Stopwatch sw = Stopwatch.StartNew();
                double tickMs = 1000.0 / Stopwatch.Frequency;
                long tMarshalEnd = Stopwatch.GetTimestamp();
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

                long tEnumStart = Stopwatch.GetTimestamp();
                List<WindowCandidate> candidates = EnumerateEligibleWindows(mon, appOnly, fgPid);
                long tEnumEnd = Stopwatch.GetTimestamp();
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

                long tBgStart = Stopwatch.GetTimestamp();
                IntPtr desktopHwnd = GetDesktopWindowHandle();
                long tBgEnd = Stopwatch.GetTimestamp();

                Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(0.0));
                _lastDriveTick = Environment.TickCount;

                // Atomically reset the resampler ONLY when no fresh Drive() sample arrived in
                // the last 50 ms. When the user is already mid-flick into the open gap, the
                // continuous pre-open Push() history is kept so AnimLoop's first frame has real
                // velocity; when stale, prior-session entries are excluded via _minValidSeq.
                _resampler.ResetIfStale(Stopwatch.GetTimestamp(), (long)(Stopwatch.Frequency * 0.050), 0.0);

                long tRegStart = Stopwatch.GetTimestamp();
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
                    desktopHwnd);
                long tRegEnd = Stopwatch.GetTimestamp();

                long tShowStart = Stopwatch.GetTimestamp();
                if (!session.InitializeAndShow())
                {
                    session.ForceCloseImmediate();
                    session = null;
                    return false;
                }
                long tShowEnd = Stopwatch.GetTimestamp();

                _session = session;
                session = null;
                _isOpen = true;
                sw.Stop();

                // Build the verbose per-window Z-order debug summary AFTER tShowEnd so none of
                // the 17-field-per-window string formatting lands on the critical open path.
                _session.BuildSourceSummary();

                // Per-step open timing (ms; all deltas from Stopwatch.GetTimestamp so the
                // measurement allocates zero heap). tb/lay/bgFallback are measured inside the
                // session and surfaced here via TaskbarSetupMs / LayoutMs / BgBuildMs; show is
                // the residual InitializeAndShow span minus those session-measured spans.
                double msMarshal = (tMarshalEnd - dispatchTicks) * tickMs;
                double msEnum = (tEnumEnd - tEnumStart) * tickMs;
                double msBgBuild = _session.BgBuildMs;
                double msBg = (tBgEnd - tBgStart) * tickMs + msBgBuild;
                double msReg = (tRegEnd - tRegStart) * tickMs;
                double msInit = (tShowEnd - tShowStart) * tickMs;
                double msTb = _session.TaskbarSetupMs;
                double msLay = _session.LayoutMs;
                double msShow = msInit - msTb - msLay - msBgBuild;
                if (msShow < 0.0) msShow = 0.0;
                Log(string.Format(
                    "ExposeOverlay: opened in {0}ms ({1}, {2} windows, bgWindows={3}, taskbarThumb={4}, {5}x{6} @ {7:F0}% DPI, desktopThumb={8}, blurredBg={9}) timing[marshal={10:F1} enum={11:F1} bg={12:F1} reg={13:F1} tb={14:F1} lay={15:F1} show={16:F1}]",
                    sw.ElapsedMilliseconds,
                    appOnly ? ("App Expose: " + appName) : "Mission Control",
                    _session.ActiveItemCount,
                    _session.BackgroundItemCount,
                    _session.HasTaskbarThumbnail,
                    mon.Width,
                    mon.Height,
                    dpiScale * 100.0,
                    _session.HasDesktopThumbnail,
                    _session.HasBlurredBg,
                    msMarshal,
                    msEnum,
                    msBg,
                    msReg,
                    msTb,
                    msLay,
                    msShow));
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

        private void OnSessionClosed(OverlaySession closedSession, long closeSeq)
        {
            if (_session == closedSession)
            {
                _session = null;
                _isOpen = false;
            }
            if (closeSeq >= 0)
            {
                _resampler.AdvanceMinValidTo(closeSeq);
            }
            Interlocked.Increment(ref _sessionGen);

            // Refresh the taskbar capture cache ~500 ms after close using a single disposable
            // coalesced timer (no ThreadPool sleep thread) so repeated quick closes coalesce
            // into one off-hot-path capture and disposal cancels it cleanly.
            if (!_disposed)
            {
                lock (_tbTimerLock)
                {
                    if (!_disposed)
                    {
                        if (_tbRefreshTimer == null)
                        {
                            _tbRefreshTimer = new System.Threading.Timer(OnTbRefreshTimerCallback, null, 500, Timeout.Infinite);
                        }
                        else
                        {
                            try { _tbRefreshTimer.Change(500, Timeout.Infinite); } catch { }
                        }
                    }
                }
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

        // ---- Off-Hot-Path Taskbar Capture Cache ----

        // Captures the composited (Acrylic) taskbar strip at the given screen rect into a
        // top-down 32bpp BGRA int[] with alpha forced to 0xFF. Returns null on any GDI failure.
        // Safe to call off the UI thread (uses a throwaway screen-compatible DC/bitmap).
        private static int[] CaptureTaskbarPixels(int screenX, int screenY, int w, int h)
        {
            if (w <= 0 || h <= 0) return null;
            IntPtr screenDc = ExposeNative.GetDC(IntPtr.Zero);
            if (screenDc == IntPtr.Zero) return null;
            IntPtr memDc = IntPtr.Zero;
            IntPtr dib = IntPtr.Zero;
            IntPtr oldObj = IntPtr.Zero;
            IntPtr bits;
            try
            {
                memDc = ExposeNative.CreateCompatibleDC(screenDc);
                if (memDc == IntPtr.Zero) return null;
                ExposeNative.BITMAPINFOHEADER bmi = new ExposeNative.BITMAPINFOHEADER();
                bmi.biSize = Marshal.SizeOf(typeof(ExposeNative.BITMAPINFOHEADER));
                bmi.biWidth = w;
                bmi.biHeight = -h; // top-down
                bmi.biPlanes = 1;
                bmi.biBitCount = 32;
                bmi.biCompression = 0;
                dib = ExposeNative.CreateDIBSection(IntPtr.Zero, ref bmi, 0, out bits, IntPtr.Zero, 0);
                if (dib == IntPtr.Zero || bits == IntPtr.Zero) return null;
                oldObj = ExposeNative.SelectObject(memDc, dib);
                if (!ExposeNative.BitBlt(memDc, 0, 0, w, h, screenDc, screenX, screenY, ExposeNative.SRCCOPY | ExposeNative.CAPTUREBLT))
                {
                    return null;
                }
                int count = w * h;
                int[] pixels = new int[count];
                Marshal.Copy(bits, pixels, 0, count);
                for (int i = 0; i < count; i++)
                {
                    pixels[i] |= unchecked((int)0xFF000000);
                }
                return pixels;
            }
            catch
            {
                return null;
            }
            finally
            {
                if (oldObj != IntPtr.Zero && memDc != IntPtr.Zero)
                {
                    try { ExposeNative.SelectObject(memDc, oldObj); } catch { }
                }
                if (dib != IntPtr.Zero) { try { ExposeNative.DeleteObject(dib); } catch { } }
                if (memDc != IntPtr.Zero) { try { ExposeNative.DeleteDC(memDc); } catch { } }
                ExposeNative.ReleaseDC(IntPtr.Zero, screenDc);
            }
        }

        // Stores a fresh taskbar capture in the cross-session cache.
        private void StoreTaskbarCapture(int[] pixels, int w, int h, int screenX, int screenY)
        {
            if (pixels == null) return;
            lock (_tbCaptureLock)
            {
                _tbCapturePixels = pixels;
                _tbCaptureW = w;
                _tbCaptureH = h;
                _tbCaptureX = screenX;
                _tbCaptureY = screenY;
                _tbCaptureTicks = Stopwatch.GetTimestamp();
            }
        }

        // Returns the cached taskbar pixels when they match the requested rect and are fresher
        // than TbCaptureMaxAgeMs; otherwise null so the caller performs a synchronous CAPTUREBLT.
        private int[] TryGetCachedTaskbarCapture(int screenX, int screenY, int w, int h)
        {
            lock (_tbCaptureLock)
            {
                if (_tbCapturePixels == null) return null;
                if (_tbCaptureW != w || _tbCaptureH != h || _tbCaptureX != screenX || _tbCaptureY != screenY)
                {
                    return null;
                }
                double ageMs = (Stopwatch.GetTimestamp() - _tbCaptureTicks) * (1000.0 / Stopwatch.Frequency);
                if (ageMs > TbCaptureMaxAgeMs) return null;
                return _tbCapturePixels;
            }
        }

        // Captures the taskbar for the monitor under the cursor into the cache. Called off the
        // hot path from Prewarm() and ~500 ms after each session close. Finds the taskbar the
        // same way a session open does (Shell_TrayWnd / Shell_SecondaryTrayWnd intersected with
        // the cursor's monitor) and stores the composited strip for instant reuse on open.
        private void RefreshTaskbarCaptureCache()
        {
            if (_disposed || _isOpen) return;
            long gen = Interlocked.Read(ref _sessionGen);
            try
            {
                ExposeNative.POINT pt;
                pt.x = 0;
                pt.y = 0;
                ExposeNative.GetCursorPos(out pt);
                MonitorInfo mon = GetMonitorForPoint(pt);

                IntPtr tray = ExposeNative.FindWindow("Shell_TrayWnd", null);
                if (tray == IntPtr.Zero || !ExposeNative.IsWindow(tray) || !ExposeNative.IsWindowVisible(tray))
                {
                    return;
                }
                ExposeNative.RECT tr;
                if (!ExposeNative.GetWindowRect(tray, out tr)) return;
                int l = Math.Max(tr.Left, mon.Left);
                int t = Math.Max(tr.Top, mon.Top);
                int r = Math.Min(tr.Right, mon.Right);
                int b = Math.Min(tr.Bottom, mon.Bottom);
                int w = r - l;
                int h = b - t;
                if (w <= 0 || h <= 0) return;
                int maxH = Math.Max(1, mon.Height - 1);
                if (h > maxH) h = maxH;
                int[] pixels = CaptureTaskbarPixels(l, t, w, h);
                if (pixels != null && !_disposed && !_isOpen && Interlocked.Read(ref _sessionGen) == gen)
                {
                    StoreTaskbarCapture(pixels, w, h, l, t);
                }
            }
            catch
            {
            }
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

        // ---- Lock-Free VBlank-Predicted Drive Resampler ----

        // A 64-slot single-producer (Drive on the input thread) / single-consumer (AnimLoop)
        // lock-free ring of (timestamp, progress) samples. Sample(targetTicks, ...) finds the
        // two samples bracketing targetTicks and linearly interpolates/extrapolates progress
        // and velocity, so the animation thread can predict the drive position at the next
        // VBlank with zero EMA lag and no 125 Hz -> 100 Hz beat judder. Writers never block.
        private sealed class DriveResampler
        {
            private const int Capacity = 64;
            private const int Mask = Capacity - 1;
            private static readonly long StaleTicks = (long)(Stopwatch.Frequency * 0.050);
            private static readonly long MinVelSpanTicks = (long)(Stopwatch.Frequency * 0.004);
            private static readonly double MaxSlopePerTick = (MaxAbsReleaseVelocity * 2.0) / Stopwatch.Frequency;

            private readonly object _writeLock = new object();
            private readonly long[] _ticks = new long[Capacity];
            private readonly long[] _progBits = new long[Capacity];
            // Monotonic write counter. The producer bumps it after writing a slot; the consumer
            // reads it first (acquire) and re-validates after reading (seqlock-style retry).
            private long _writeSeq;
            // Lower sequence bound excluding samples prior to a gesture/session boundary.
            private long _minValidSeq;

            // Current monotonic write sequence (exclusive upper bound of pushed samples).
            public long CurrentSeq
            {
                get { return Interlocked.Read(ref _writeSeq); }
            }

            // Seal all samples pushed so far so subsequent gestures never blend across them.
            public void MarkBoundary()
            {
                lock (_writeLock)
                {
                    long seq = Interlocked.Read(ref _writeSeq);
                    if (seq > Interlocked.Read(ref _minValidSeq))
                    {
                        Interlocked.Exchange(ref _minValidSeq, seq);
                    }
                }
            }

            // Monotonically advance the minimum valid sequence up to seq (clamped to _writeSeq)
            // without discarding any newer samples pushed after seq.
            public void AdvanceMinValidTo(long seq)
            {
                lock (_writeLock)
                {
                    long curWrite = Interlocked.Read(ref _writeSeq);
                    if (seq > curWrite) seq = curWrite;
                    if (seq > Interlocked.Read(ref _minValidSeq))
                    {
                        Interlocked.Exchange(ref _minValidSeq, seq);
                    }
                }
            }

            // Push one timestamped progress sample. Serialized with boundary updates so a
            // reset can never interleave with an in-flight input sample.
            public void Push(long ticks, double progress)
            {
                lock (_writeLock)
                {
                    long seq = Interlocked.Read(ref _writeSeq);
                    int slot = (int)(seq & Mask);
                    Thread.VolatileWrite(ref _ticks[slot], ticks);
                    Thread.VolatileWrite(ref _progBits[slot], BitConverter.DoubleToInt64Bits(progress));
                    // Publish the slot last so a concurrent Sample() that observes the new seq is
                    // guaranteed to see the matching ticks + progress already written.
                    Interlocked.Increment(ref _writeSeq);
                }
            }

            // Atomically resets the active gesture history if no sample arrived within staleTicks,
            // excluding prior-session entries and seeding (nowTicks, initialProg) as the baseline.
            public void ResetIfStale(long nowTicks, long staleTicks, double initialProg)
            {
                lock (_writeLock)
                {
                    long seq = Interlocked.Read(ref _writeSeq);
                    long minValid = Interlocked.Read(ref _minValidSeq);
                    bool isStale = true;
                    if (seq > minValid)
                    {
                        int newest = (int)((seq - 1) & Mask);
                        long newestTicks = Thread.VolatileRead(ref _ticks[newest]);
                        isStale = (nowTicks - newestTicks) > staleTicks;
                    }
                    if (isStale)
                    {
                        Interlocked.Exchange(ref _minValidSeq, seq);
                        int slot = (int)(seq & Mask);
                        Thread.VolatileWrite(ref _ticks[slot], nowTicks);
                        Thread.VolatileWrite(ref _progBits[slot], BitConverter.DoubleToInt64Bits(initialProg));
                        Interlocked.Increment(ref _writeSeq);
                    }
                }
            }

            // Ticks of the most recent valid sample, or long.MinValue if none is available.
            public long LastTicks
            {
                get
                {
                    for (int attempt = 0; attempt < 3; attempt++)
                    {
                        long seq = Interlocked.Read(ref _writeSeq);
                        long minValid = Interlocked.Read(ref _minValidSeq);
                        if (seq <= minValid) return long.MinValue;
                        int slot = (int)((seq - 1) & Mask);
                        long t = Thread.VolatileRead(ref _ticks[slot]);
                        if ((Interlocked.Read(ref _writeSeq) - seq) < (Capacity - 2)
                            && Interlocked.Read(ref _minValidSeq) == minValid)
                        {
                            return t;
                        }
                    }
                    return long.MinValue;
                }
            }

            // Total samples pushed since construction (saturating counter; never resets).
            public long Count
            {
                get { return Interlocked.Read(ref _writeSeq); }
            }

            // Resample the drive position at targetTicks (QPC epoch). Respects gesture
            // boundaries (gaps > 50 ms), computes velocity over >= 4 ms, clamps velocity to
            // +/- 2 * MaxAbsReleaseVelocity, and snaps to newest with zero velocity once the
            // finger has been idle past maxExtrapTicks. Retries up to 3 times on concurrent
            // wrap/reset. Output: resampled progress in prog, derivative in dProgPerTick.
            public bool Sample(long targetTicks, long maxExtrapTicks, out double prog, out double dProgPerTick)
            {
                prog = 0.0;
                dProgPerTick = 0.0;
                const int maxCount = Capacity - 2;

                for (int attempt = 0; attempt < 3; attempt++)
                {
                    long seq = Interlocked.Read(ref _writeSeq);
                    long minValid = Interlocked.Read(ref _minValidSeq);
                    if (seq <= minValid) return false;

                    long available = seq - minValid;
                    int n = available < maxCount ? (int)available : maxCount;
                    int newest = (int)((seq - 1) & Mask);
                    int maxKRead = 0;
                    long newestTicks = Thread.VolatileRead(ref _ticks[newest]);
                    double newestProg = BitConverter.Int64BitsToDouble(Thread.VolatileRead(ref _progBits[newest]));

                    double localProg = newestProg;
                    double localSlope = 0.0;

                    if (n == 1)
                    {
                        localProg = newestProg;
                        localSlope = 0.0;
                    }
                    else
                    {
                        // Compute velocity over a small window (>= 4 ms) without crossing any
                        // stale gesture gap (> 50 ms).
                        double slope = 0.0;
                        long prevHiTicks = newestTicks;
                        long velRefTicks = newestTicks;
                        double velRefProg = newestProg;
                        bool haveVelRef = false;
                        for (int k = 1; k < n; k++)
                        {
                            if (k > maxKRead) maxKRead = k;
                            int idx = (int)((seq - 1 - k) & Mask);
                            long tk = Thread.VolatileRead(ref _ticks[idx]);
                            double pk = BitConverter.Int64BitsToDouble(Thread.VolatileRead(ref _progBits[idx]));
                            if ((prevHiTicks - tk) > StaleTicks)
                            {
                                break;
                            }
                            velRefTicks = tk;
                            velRefProg = pk;
                            haveVelRef = true;
                            prevHiTicks = tk;
                            if ((newestTicks - tk) >= MinVelSpanTicks)
                            {
                                break;
                            }
                        }
                        if (haveVelRef)
                        {
                            long span = newestTicks - velRefTicks;
                            if (span > 0)
                            {
                                slope = (newestProg - velRefProg) / span;
                                if (slope > MaxSlopePerTick) slope = MaxSlopePerTick;
                                else if (slope < -MaxSlopePerTick) slope = -MaxSlopePerTick;
                            }
                        }

                        if (targetTicks >= newestTicks)
                        {
                            long dt = targetTicks - newestTicks;
                            if (maxExtrapTicks > 0 && dt > maxExtrapTicks)
                            {
                                // Stationary-finger / idle cap: snap cleanly with zero velocity.
                                localProg = newestProg;
                                localSlope = 0.0;
                            }
                            else
                            {
                                localProg = newestProg + slope * dt;
                                localSlope = slope;
                            }
                        }
                        else
                        {
                            // Scan older pairs (newest-to-oldest) for the bracket containing
                            // targetTicks, stopping at any stale gesture boundary.
                            long hiTicks = newestTicks;
                            double hiProg = newestProg;
                            bool bracketed = false;
                            for (int k = 1; k < n; k++)
                            {
                                if (k > maxKRead) maxKRead = k;
                                int loIdx = (int)((seq - 1 - k) & Mask);
                                long loTicks = Thread.VolatileRead(ref _ticks[loIdx]);
                                double loProg = BitConverter.Int64BitsToDouble(Thread.VolatileRead(ref _progBits[loIdx]));
                                if ((hiTicks - loTicks) > StaleTicks)
                                {
                                    localProg = hiProg;
                                    localSlope = 0.0;
                                    bracketed = true;
                                    break;
                                }
                                if (targetTicks >= loTicks)
                                {
                                    long segSpan = hiTicks - loTicks;
                                    if (segSpan <= 0)
                                    {
                                        localProg = hiProg;
                                        localSlope = 0.0;
                                    }
                                    else
                                    {
                                        double t = (double)(targetTicks - loTicks) / segSpan;
                                        localProg = loProg + (hiProg - loProg) * t;
                                        double segSlope = (hiProg - loProg) / segSpan;
                                        if (segSlope > MaxSlopePerTick) segSlope = MaxSlopePerTick;
                                        else if (segSlope < -MaxSlopePerTick) segSlope = -MaxSlopePerTick;
                                        localSlope = segSlope;
                                    }
                                    bracketed = true;
                                    break;
                                }
                                hiTicks = loTicks;
                                hiProg = loProg;
                            }
                            if (!bracketed)
                            {
                                localProg = hiProg;
                                localSlope = 0.0;
                            }
                        }
                    }

                    long afterSeq = Interlocked.Read(ref _writeSeq);
                    if (afterSeq >= seq
                        && (afterSeq - seq) < (Capacity - 1 - maxKRead)
                        && Interlocked.Read(ref _minValidSeq) == minValid)
                    {
                        prog = localProg;
                        dProgPerTick = localSlope;
                        return true;
                    }
                }

                return false;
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
            private TbCurtainForm _tbCurtainForm;
            private IntPtr _tbCurtainHwnd;
            private int _tbCurtainW, _tbCurtainH;
            private int _tbCurtainX, _tbCurtainY;
            private int _lastTbAlpha = -1;
            private bool _hasTbCurtain;
            private bool _tbCurtainSuppressed;
            // Smooth off-screen slide of the taskbar (full opacity, real Acrylic blur
            // preserved). Docked edge is resolved once at open: axis is -1/0/+1 per X/Y.
            private int _tbSlideAxisX;
            private int _tbSlideAxisY;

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
            private long _closeResamplerSeq = -1;
            // Reusable DWM frame snapshot buffer: grown only when the item count rises,
            // so ApplyDwmFrameLocked allocates zero bytes on the 100 Hz animation path.
            private DwmFrameSnap[] _snapBuf;
            private volatile int _settleSeq;
            private int _lastAnimSettleSeq;
            private double _prog;
            private double _target;
            private double _goal;
            private double _velocity;
            private double _maxTravelPx = 1000.0;
            private bool _restoreFocus = true;
            private IntPtr _pickedWindow;
            private volatile bool _hasPickedWindow;
            private volatile int _hoverIndex = -1;
            private long _hoverWindowRaw;
            private volatile bool _hoverClose;
            private int _lastRenderedHover = -2;
            private bool _lastRenderedHoverClose;
            private bool _lastRenderedIcons;
            private int _lastRenderedCount = -1;
            // Coalesce chrome redraw posts: at most one RenderChromeIfNeeded delegate is
            // ever queued on the STA UI thread at a time (0 = idle, 1 = one post in flight).
            private int _chromeRedrawQueued;
            private int _chromeRedrawForce;
            // Zero-raster chrome fade state. _chromeBitmapReady is set once the full chrome
            // bitmap has been rasterized at its resting positions; while it is set and
            // _chromeContentDirty is false, the opacity fade is driven entirely by
            // SetOpacityFast (no GDI+ re-raster). Any content change (hover, close-button
            // hover, async icon load, window removed) sets _chromeContentDirty to force one
            // full re-raster at the next redraw.
            private volatile bool _chromeBitmapReady;
            private volatile bool _chromeContentDirty;
            private string _lastLayoutSummary = string.Empty;
            private string _lastSourceSummary = string.Empty;
            // Per-step open timing (ms), measured on the open path and surfaced to BeginInternal.
            private double _taskbarSetupMs;
            private double _layoutMs;

            // Phase 0 per-frame telemetry, accumulated on the animation thread and summarized
            // on session close. _perfRenderMs holds per-frame ApplyDwmFrame durations and
            // _perfFlushMs holds per-frame DwmFlush intervals (both in ms); samples past
            // PerfCap are dropped so the arrays allocate once. _perfInSamples counts resampler
            // pushes consumed; _perfDwmMissed/_perfDwmDropped track DWM composition deltas.
            private const int PerfCap = 4096;
            private readonly double[] _perfRenderMs = new double[PerfCap];
            private readonly double[] _perfFlushMs = new double[PerfCap];
            private int _perfRenderCount;
            private int _perfFlushCount;
            private int _perfFrameCount;
            private long _perfInSamples;
            private ulong _perfDwmMissed;
            private ulong _perfDwmDropped;
            private bool _perfLogged;

            // Cached fonts and brushes for crisp GDI+ chrome rendering.
            private readonly Font _headerFont;
            private readonly Font _headerSubFont;
            private readonly Font _titleFont;

            // Win32 idle safety watchdog.
            private System.Windows.Forms.Timer _watchdog;
            private int _openedTick;
            private double _bgBuildMs;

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

            public double TaskbarSetupMs
            {
                get { return _taskbarSetupMs; }
            }

            public double BgBuildMs
            {
                get { return _bgBuildMs; }
            }

            internal void LogMessage(string message)
            {
                _owner.Log(message);
            }

            public double LayoutMs
            {
                get { return _layoutMs; }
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
                IntPtr desktopHwnd)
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
                _blurredBg = null;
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

                _hostForm = _owner.AcquireHostForm(this, _monitor.Left, _monitor.Top, _monitor.Width, overlayH);
                _hostHwnd = _hostForm.Handle;

                // Disable Windows 11 rounded corners on the fullscreen overlay host.
                int noRound = ExposeNative.DWMWCP_DONOTROUND;
                ExposeNative.DwmSetWindowAttributeInt(_hostHwnd, ExposeNative.DWMWA_WINDOW_CORNER_PREFERENCE, ref noRound, 4);

                // Start completely transparent until thumbnails are registered.
                _lastHostAlpha = 0;
                ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, 0, ExposeNative.LWA_ALPHA);

                // 1) Register live desktop thumbnail FIRST so it sits behind all window thumbnails.
                RegisterDesktopThumbnail();

                // Only build the blurred backdrop fallback when no live desktop thumbnail is
                // available (when _hasDesktopThumb is true the live desktop covers the host
                // opaquely and _blurredBg is never painted).
                if (!_hasDesktopThumb)
                {
                    long tBgBuildStart = Stopwatch.GetTimestamp();
                    _blurredBg = _owner.GetOrBuildBackdropBitmap(_monitor.Width, _monitor.Height, _darkMode, true);
                    _bgBuildMs = (Stopwatch.GetTimestamp() - tBgBuildStart) * (1000.0 / Stopwatch.Frequency);
                }
                else
                {
                    _blurredBg = null;
                    _bgBuildMs = 0.0;
                }

                // With a live desktop thumbnail the host is covered opaquely, so drop the
                // hidden full-screen WinForms double-buffer back-buffer (see the host form).
                _hostForm.SetDesktopThumbDoubleBuffering(_hasDesktopThumb);

                // 2) Register every window thumbnail FORWARD (bottom-to-top: _items[0] backmost
                //    first, _items[Count-1] frontmost last) so DWM composites the exact real
                //    desktop Z-order. Query DwmQueryThumbnailSourceSize for proportional DPI scaling.
                int validActiveCount = 0;
                bool hasFullscreenCover = false;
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
                            // Hot-path logging removed: the 17-arg per-window string.Format that
                            // used to run here is rebuilt off the critical open path by
                            // BuildSourceSummary() after the overlay is shown.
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
                Stopwatch tbSw = Stopwatch.StartNew();
                TryCaptureTaskbarCurtain(!hasFullscreenCover);
                if (!hasFullscreenCover && !_hasTbCurtain)
                {
                    lock (_dwmLock)
                    {
                        RegisterTaskbarThumbnailLocked();
                    }
                }
                tbSw.Stop();
                _taskbarSetupMs = tbSw.Elapsed.TotalMilliseconds;


                // 3) Compute balanced, aspect-preserving Expose grid layout (active items only).
                ComputeLayout();

                // Precompute max window edge displacement (physical px) for sub-pixel close settle.
                double maxTravel = 200.0;
                lock (_itemsLock)
                {
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (it.Dead || it.IsBackgroundOnly) continue;
                        double dL = Math.Abs((double)it.To.Left - (double)it.From.Left);
                        double dT = Math.Abs((double)it.To.Top - (double)it.From.Top);
                        double dR = Math.Abs((double)it.To.Right - (double)it.From.Right);
                        double dB = Math.Abs((double)it.To.Bottom - (double)it.From.Bottom);
                        double d = Math.Max(Math.Max(dL, dT), Math.Max(dR, dB));
                        if (d > maxTravel) maxTravel = d;
                    }
                }
                _maxTravelPx = maxTravel;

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
                    if (!_hostForm.Visible)
                    {
                        _hostForm.Show();
                    }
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

                    // 6) Acquire owned click-through ChromeForm right above host thumbnails.
                    if (_closing || _hostForm == null)
                    {
                        return false;
                    }
                    _chromeForm = _owner.AcquireChromeForm(_monitor.Width, overlayH, _monitor.Left, _monitor.Top);
                    _chromeHwnd = _chromeForm.Handle;
                    if (_chromeForm.Owner != _hostForm)
                    {
                        _chromeForm.Owner = _hostForm;
                    }
                    if (!_chromeForm.Visible)
                    {
                        _chromeForm.Show();
                    }
                    ExposeNative.SetWindowPos(
                        _chromeHwnd,
                        ExposeNative.HWND_TOPMOST,
                        _monitor.Left,
                        _monitor.Top,
                        _monitor.Width,
                        overlayH,
                        ExposeNative.SWP_NOACTIVATE | ExposeNative.SWP_SHOWWINDOW);

                    // Synchronously promote host to foreground so Shell_TrayWnd drops behind
                    // the overlay immediately and Esc / Enter / Deactivate work reliably.
                    _openedTick = Environment.TickCount;
                    ForceForeground(_hostHwnd, true);
                    if (_hostForm != null && !_hostForm.IsDisposed)
                    {
                        _hostForm.Activate();
                    }

                    // Re-assert strict bottom-to-top topmost Z-order after activation:
                    // HostForm (above Shell_TrayWnd) < TbCurtainForm < ChromeForm.
                    ExposeNative.SetWindowPos(
                        _hostHwnd,
                        ExposeNative.HWND_TOPMOST,
                        _monitor.Left,
                        _monitor.Top,
                        _monitor.Width,
                        overlayH,
                        ExposeNative.SWP_SHOWWINDOW);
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
                    }
                    if (_chromeHwnd != IntPtr.Zero)
                    {
                        ExposeNative.SetWindowPos(
                            _chromeHwnd,
                            ExposeNative.HWND_TOPMOST,
                            0, 0, 0, 0,
                            ExposeNative.SWP_NOACTIVATE | ExposeNative.SWP_NOMOVE | ExposeNative.SWP_NOSIZE | ExposeNative.SWP_SHOWWINDOW);
                    }
                }
                finally
                {
                    _initializing = false;
                }
                if (_closing || _hostForm == null)
                {
                    CleanupResources();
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
                try { _animThread.Priority = ThreadPriority.Highest; } catch { }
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

                // Deferred initial full chrome raster: queue one forced redraw right after
                // showing so the single full-opacity chrome bitmap is rasterized ONCE at the
                // resting positions and presented at currentOpacity (== 0 while _prog < 0.72),
                // warming it in DWM VRAM before _prog reaches 0.72. From then on the fade is
                // driven entirely by SetOpacityFast with zero GDI+ re-raster.
                _chromeBitmapReady = false;
                _chromeContentDirty = false;
                QueueChromeRedraw(true);
                return true;
            }

            // Rebuilds the detailed ExposeZOrder debug line from the registered _items off the
            // hot path. Produces the identical token layout the old in-loop formatter emitted.
            internal void BuildSourceSummary()
            {
                bool hasFullscreenCover = _initialHasFullscreenCover;
                StringBuilder zLog = new StringBuilder();
                lock (_itemsLock)
                {
                    for (int i = 0; i < _items.Count; i++)
                    {
                        ExposeItem it = _items[i];
                        if (zLog.Length > 0) zLog.Append(" | ");
                        string sn = it.ProcessName ?? "App";
                        if (sn.Length > 14) sn = sn.Substring(0, 14);
                        zLog.Append(string.Format(
                            "[{0}:{1}{2}] outer=({3},{4},{5},{6}) frame=({7},{8},{9},{10}) srcSz={11}x{12} src=({13},{14},{15},{16})",
                            i,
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

                _lastSourceSummary = string.Format(
                    "ExposeZOrder(b->t): {0} | taskbar={1} fsCover={2}",
                    zLog.ToString(),
                    _hasTaskbarThumb ? string.Format("({0:F0},{1:F0} {2:F0}x{3:F0})", _taskbarFrom.X, _taskbarFrom.Y, _taskbarFrom.Width, _taskbarFrom.Height) : "none",
                    hasFullscreenCover);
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

                // Fast path: reuse the cross-session cached composited strip when it matches
                // this taskbar rect and is fresh (< 60 s), skipping the blocking CAPTUREBLT
                // entirely (~0.1 ms instead of 40-91 ms). Cache miss falls through to a
                // synchronous CAPTUREBLT below, which also refreshes the cache.
                int[] cachedPixels = _owner.TryGetCachedTaskbarCapture(tbScreenL, tbScreenT, tbW, tbH);
                if (cachedPixels != null)
                {
                    ResolveCurtainGeometryAndAxis(tbScreenL, tbScreenT, tbW, tbH);
                    if (BuildAndShowCurtain(cachedPixels, tbScreenL, tbScreenT, tbW, tbH))
                    {
                        return;
                    }
                    // Build failed on the cached path: reset and fall through to CAPTUREBLT.
                    _hasTbCurtain = false;
                }

                // Cache miss: synchronous CAPTUREBLT into an int[] (also refreshes the cache
                // for the next open), then build the curtain from those pixels. Capturing to a
                // pixel buffer unifies the cache-hit and cache-miss build on the pixel ctor.
                int[] freshPixels = CaptureTaskbarPixels(tbScreenL, tbScreenT, tbW, tbH);
                if (freshPixels == null)
                {
                    return;
                }
                _owner.StoreTaskbarCapture(freshPixels, tbW, tbH, tbScreenL, tbScreenT);
                ResolveCurtainGeometryAndAxis(tbScreenL, tbScreenT, tbW, tbH);
                BuildAndShowCurtain(freshPixels, tbScreenL, tbScreenT, tbW, tbH);
            }

            // Resolves the curtain geometry fields and the docked-edge slide axis from the
            // intersected taskbar screen rect. The edge the strip hugs is the slide-out
            // direction (bottom is the Win11 default).
            private void ResolveCurtainGeometryAndAxis(int tbScreenL, int tbScreenT, int tbW, int tbH)
            {
                _tbCurtainW = tbW;
                _tbCurtainH = tbH;
                _tbCurtainX = tbScreenL;
                _tbCurtainY = tbScreenT;

                _tbSlideAxisX = 0;
                _tbSlideAxisY = 0;
                int tbDistLeft = tbScreenL - _monitor.Left;
                int tbDistTop = tbScreenT - _monitor.Top;
                int tbDistRight = _monitor.Right - (tbScreenL + tbW);
                int tbDistBottom = _monitor.Bottom - (tbScreenT + tbH);
                if (tbW >= tbH)
                {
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
                    if (tbDistLeft <= tbDistRight)
                    {
                        _tbSlideAxisX = -1;
                    }
                    else
                    {
                        _tbSlideAxisX = 1;
                    }
                }
            }

            // Builds the curtain window from pre-captured pixels, parents it to the host,
            // shows it without activation, resolves the zero-byte-move eligibility, and
            // presents the initial resting frame. Returns true on success. On failure it
            // disposes cleanly and leaves _hasTbCurtain = false so the DWM fallback runs.
            private bool BuildAndShowCurtain(int[] pixels, int tbScreenL, int tbScreenT, int tbW, int tbH)
            {
                try
                {
                    _tbCurtainForm = new TbCurtainForm(this, tbW, tbH, pixels);
                    if (!_tbCurtainForm.IsSurfaceValid)
                    {
                        try { _tbCurtainForm.Dispose(); } catch { }
                        _tbCurtainForm = null;
                        _tbCurtainHwnd = IntPtr.Zero;
                        _tbCurtainW = 0;
                        _tbCurtainH = 0;
                        _tbCurtainX = 0;
                        _tbCurtainY = 0;
                        _hasTbCurtain = false;
                        return false;
                    }

                    _tbCurtainForm.StartPosition = FormStartPosition.Manual;
                    _tbCurtainForm.ShowInTaskbar = false;
                    _tbCurtainForm.Bounds = new Rectangle(tbScreenL, tbScreenT, tbW, tbH);
                    _tbCurtainHwnd = _tbCurtainForm.Handle;

                    // Lock the curtain as a Win32 owned window of the host so the Z-order
                    // (ChromeForm > TbCurtainForm > HostForm) survives activation changes.
                    if (_hostHwnd != IntPtr.Zero && _tbCurtainHwnd != IntPtr.Zero)
                    {
                        ExposeNative.SetWindowLongPtr(_tbCurtainHwnd, ExposeNative.GWLP_HWNDPARENT, _hostHwnd);
                    }

                    ExposeNative.ShowWindow(_tbCurtainHwnd, ExposeNative.SW_SHOWNOACTIVATE);
                    // Resolve once per session whether an adjacent monitor borders the docked
                    // edge. If none does, the full-height strip can slide off-screen via a
                    // zero-byte position-only move instead of re-uploading a clipped DIB.
                    _tbCurtainForm.SetCanZeroByteMove(!AdjacentMonitorBordersTaskbarEdge());
                    // Present the initial resting frame via UpdateLayeredWindow so the curtain
                    // starts crisp and opaque at p = 0.0 with zero flash.
                    byte initialAlpha = _tbCurtainSuppressed ? (byte)0 : (byte)255;
                    _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, _tbCurtainW, _tbCurtainH, 0, 0, initialAlpha);
                    _hasTbCurtain = true;
                    _lastTbAlpha = initialAlpha;
                    return true;
                }
                catch (Exception ex)
                {
                    _owner.Log("ExposeOverlay: TryCaptureTaskbarCurtain show failed, falling back to thumbnail: " + ex.Message);
                    if (_tbCurtainForm != null)
                    {
                        try { _tbCurtainForm.Dispose(); } catch { }
                        _tbCurtainForm = null;
                    }
                    _tbCurtainHwnd = IntPtr.Zero;
                    _tbCurtainW = 0;
                    _tbCurtainH = 0;
                    _tbCurtainX = 0;
                    _tbCurtainY = 0;
                    _hasTbCurtain = false;
                    return false;
                }
            }

            // True when another monitor's bounds abut the docked taskbar edge (the edge the
            // curtain slides toward). When false, the curtain can slide fully off-screen with
            // a zero-byte position-only move and never bleed onto an adjacent display.
            private bool AdjacentMonitorBordersTaskbarEdge()
            {
                try
                {
                    Screen[] screens = Screen.AllScreens;
                    if (screens == null || screens.Length <= 1)
                    {
                        return false;
                    }
                    for (int i = 0; i < screens.Length; i++)
                    {
                        Rectangle b = screens[i].Bounds;
                        // Skip this monitor itself.
                        if (b.Left == _monitor.Left && b.Top == _monitor.Top
                            && b.Right == _monitor.Right && b.Bottom == _monitor.Bottom)
                        {
                            continue;
                        }
                        if (_tbSlideAxisY > 0 && b.Top >= _monitor.Bottom - 2
                            && b.Right > _monitor.Left && b.Left < _monitor.Right)
                        {
                            return true; // monitor below a bottom-docked taskbar
                        }
                        if (_tbSlideAxisY < 0 && b.Bottom <= _monitor.Top + 2
                            && b.Right > _monitor.Left && b.Left < _monitor.Right)
                        {
                            return true; // monitor above a top-docked taskbar
                        }
                        if (_tbSlideAxisX > 0 && b.Left >= _monitor.Right - 2
                            && b.Bottom > _monitor.Top && b.Top < _monitor.Bottom)
                        {
                            return true; // monitor right of a right-docked taskbar
                        }
                        if (_tbSlideAxisX < 0 && b.Right <= _monitor.Left + 2
                            && b.Bottom > _monitor.Top && b.Top < _monitor.Bottom)
                        {
                            return true; // monitor left of a left-docked taskbar
                        }
                    }
                }
                catch
                {
                }
                return false;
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
                        && _tbCurtainForm != null
                        && !_tbCurtainForm.IsDisposed
                        && _lastTbAlpha != 0)
                    {
                        _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, 1, 1, 0, 0, 0);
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
                bool changed = (_hoverIndex != -1 || _hoverClose);
                _hoverIndex = -1;
                SetHoverWindow(IntPtr.Zero);
                _hoverClose = false;
                // Only force a full chrome re-raster when the visible hover state actually
                // changed. A no-op clear must not dirty the 49.3 MB chrome bitmap.
                if (changed)
                {
                    _chromeContentDirty = true;
                }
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
                    // When promoting for close, the closing fast path in RenderChromeIfNeeded
                    // fades the cached chrome bitmap with zero re-raster, so a redraw here would
                    // only risk a redundant 49.3 MB raster. Queue a redraw only when not closing.
                    if (!IsClosingWithPick())
                    {
                        QueueChromeRedraw(false);
                    }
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

            public void RecordCloseResamplerSeq(long seq)
            {
                if (seq < 0) return;
                lock (_driveLock)
                {
                    if (Interlocked.Read(ref _closeResamplerSeq) < 0)
                    {
                        Interlocked.Exchange(ref _closeResamplerSeq, seq);
                    }
                }
            }

            public void Settle(bool open, double releaseVelocity, bool useReleaseVelocity)
            {
                if (_closing) return;
                long closeSeqToSeal = -1;
                lock (_driveLock)
                {
                    long seq = Interlocked.Read(ref _owner._driveSeq);
                    Interlocked.Exchange(ref _settledDriveSeq, seq);
                    _lastAnimDriveSeq = seq;
                    _driven = false;
                    _goal = open ? 1.0 : 0.0;
                    if (open)
                    {
                        Interlocked.Exchange(ref _closeResamplerSeq, -1);
                    }
                    else
                    {
                        long existingCloseSeq = Interlocked.Read(ref _closeResamplerSeq);
                        if (existingCloseSeq < 0)
                        {
                            existingCloseSeq = _owner._resampler.CurrentSeq;
                            Interlocked.Exchange(ref _closeResamplerSeq, existingCloseSeq);
                        }
                        closeSeqToSeal = existingCloseSeq;
                    }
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
                if (closeSeqToSeal >= 0)
                {
                    _owner._resampler.AdvanceMinValidTo(closeSeqToSeal);
                }
                if (open)
                {
                    Interlocked.Exchange(ref _closingDragEvalFlag, 0);
                    if (_hasPickedWindow)
                    {
                        RestoreOriginalZOrderFromCancel();
                    }
                    if (_hoverIndex != _lastRenderedHover || _hoverClose != _lastRenderedHoverClose)
                    {
                        _chromeContentDirty = true;
                        QueueChromeRedraw(false);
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
                _layoutMs = layoutSw.Elapsed.TotalMilliseconds;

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

                // VBlank prediction + telemetry state (anim thread only; no locks needed).
                DriveResampler resampler = _owner.Resampler;
                long baselineInSamples = resampler.Count;
                int tiStructSize = Marshal.SizeOf(typeof(ExposeNative.DWM_TIMING_INFO));
                bool haveDwmBaseline = false;
                ulong lastDwmMissed = 0;
                ulong lastDwmDropped = 0;
                long lastFlushTicks = watch.ElapsedTicks;
                // delayTicks: output latency to subtract from the predicted VBlank so the
                // resampled position matches what the user sees. maxExtrapTicks: never
                // extrapolate the drive further than ~2 refresh periods into the future.
                long delayTicks = (long)(Stopwatch.Frequency * 0.004);
                long maxExtrapTicks = (long)(Stopwatch.Frequency * Math.Min(0.040, _displayDt * 2.0));

                // macOS-grade pacing: request MMCSS "Games" scheduling and 1 ms timer
                // resolution for the duration of this animation thread only. Both are
                // best-effort; a finally block always reverts them with zero leaks.
                IntPtr mmcssHandle = IntPtr.Zero;
                bool timerPeriodSet = false;
                try
                {
                    uint mmcssTaskIdx = 0;
                    try { mmcssHandle = ExposeNative.AvSetMmThreadCharacteristicsW("Games", ref mmcssTaskIdx); }
                    catch { mmcssHandle = IntPtr.Zero; }
                }
                catch
                {
                }
                try { if (ExposeNative.timeBeginPeriod(1) == 0) timerPeriodSet = true; }
                catch { timerPeriodSet = false; }

                try
                {
                    while (!_stopAnim && !_closing)
                    {
                        bool shouldSleep = false;
                        bool isDriven = false;
                        double driveTarget = 0.0;
                        double settleGoal = 0.0;
                        double localVel = 0.0;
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
                                    Interlocked.Exchange(ref _closeResamplerSeq, -1);
                                }
                                frameDriveSeq = latestSeq;
                                frameSettleSeq = _settleSeq;
                                _lastAnimSettleSeq = frameSettleSeq;
                                isDriven = _driven;
                                driveTarget = _target;
                                settleGoal = _goal;
                                localVel = _velocity;
                            }
                        }

                        if (shouldSleep)
                        {
                            if (_stopAnim || _closing) break;
                            try { _animWake.Wait(120); }
                            catch (ObjectDisposedException) { break; }
                            lastTicks = watch.ElapsedTicks;
                            lastFlushTicks = lastTicks;
                            haveDwmBaseline = false;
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
                            if (slewClamp)
                            {
                                if (Math.Abs(diff) < 0.0008)
                                {
                                    _prog = driveTarget;
                                    lock (_driveLock)
                                    {
                                        if (_settleSeq == frameSettleSeq)
                                        {
                                            _velocity *= 0.5;
                                            if (Math.Abs(_velocity) < 0.02) _velocity = 0.0;
                                        }
                                    }
                                    reachedRest = true;
                                }
                                else
                                {
                                    // Smooth responsive tracking with slew cap to prevent
                                    // first-frame jumps after overlay registration latency.
                                    double alpha = 1.0 - Math.Exp(-rawDt * 45.0);
                                    double step = diff * alpha;
                                    if (step > maxProgStep) step = maxProgStep;
                                    else if (step < -maxProgStep) step = -maxProgStep;
                                    lock (_driveLock)
                                    {
                                        if (_settleSeq == frameSettleSeq)
                                        {
                                            _velocity = _velocity * 0.55 + (step / rawDt) * 0.45;
                                        }
                                    }
                                    _prog += step;
                                }
                            }
                            else
                            {
                                // Live 1:1 drag (trackpad/mouse). Resample the drive position
                                // at the predicted next VBlank using Stopwatch.GetTimestamp()
                                // (same boot-time QPC epoch as DriveResampler.Push), so the
                                // overlay tracks the finger with zero EMA lag and no beat judder.
                                long nowQpc = Stopwatch.GetTimestamp();
                                long predictedVBlank = nowQpc + (long)(_displayDt * freq) - delayTicks;
                                double sampledProg;
                                double dProgPerTick;
                                bool haveSample = resampler.Sample(predictedVBlank, maxExtrapTicks, out sampledProg, out dProgPerTick);
                                long newestTicks = resampler.LastTicks;
                                bool inputIdle = (newestTicks == long.MinValue) || ((nowQpc - newestTicks) > maxExtrapTicks);
                                if (haveSample)
                                {
                                    // Clamp the resampled position to the valid range so an
                                    // over-eager extrapolation never overshoots.
                                    if (sampledProg < 0.0) sampledProg = 0.0;
                                    if (sampledProg > 2.5) sampledProg = 2.5;
                                    _prog = sampledProg;
                                    // Velocity (progress/sec) from the resampler derivative,
                                    // clamped and guarded against concurrent Settle().
                                    double sampledVel = dProgPerTick * freq;
                                    double velCap = MaxAbsReleaseVelocity * 2.0;
                                    if (sampledVel > velCap) sampledVel = velCap;
                                    else if (sampledVel < -velCap) sampledVel = -velCap;
                                    lock (_driveLock)
                                    {
                                        if (_settleSeq == frameSettleSeq)
                                        {
                                            _velocity = sampledVel;
                                        }
                                    }
                                }
                                else
                                {
                                    // No samples yet: fall back to tight exponential tracking.
                                    double alpha = 1.0 - Math.Exp(-rawDt * 140.0);
                                    double step = diff * alpha;
                                    lock (_driveLock)
                                    {
                                        if (_settleSeq == frameSettleSeq)
                                        {
                                            _velocity = _velocity * 0.55 + (step / rawDt) * 0.45;
                                        }
                                    }
                                    _prog += step;
                                }

                                if (inputIdle && Math.Abs(driveTarget - _prog) < 0.0008)
                                {
                                    _prog = driveTarget;
                                    lock (_driveLock)
                                    {
                                        if (_settleSeq == frameSettleSeq)
                                        {
                                            _velocity *= 0.5;
                                            if (Math.Abs(_velocity) < 0.02) _velocity = 0.0;
                                        }
                                    }
                                    reachedRest = true;
                                }
                            }
                        }
                        else if (slewClamp)
                        {
                            double prevProg = _prog;
                            Spring1D spring = new Spring1D(_prog, localVel);
                            spring.Step(settleGoal, SpringOmega, SpringZeta, rawDt);
                            double sStep = spring.Value - prevProg;
                            if (sStep > maxProgStep)
                            {
                                _prog = prevProg + maxProgStep;
                                localVel = maxProgStep / rawDt;
                            }
                            else if (sStep < -maxProgStep)
                            {
                                _prog = prevProg - maxProgStep;
                                localVel = -maxProgStep / rawDt;
                            }
                            else
                            {
                                localVel = spring.Velocity;
                                _prog = spring.Value;
                            }
                            if (_prog < 0.0) _prog = 0.0;
                            if (_prog > 1.15) _prog = 1.15;

                            bool settled;
                            if (settleGoal <= 0.0)
                            {
                                double remPx = Math.Abs(_prog) * _maxTravelPx;
                                double velPx = Math.Abs(localVel) * _maxTravelPx;
                                double closeSubPx = Math.Max(0.75, 0.75 * _dpi);
                                double closeMaxVelPx = 120.0 * Math.Max(1.0, _dpi);
                                settled = _prog <= 0.0 || (remPx <= closeSubPx && velPx <= closeMaxVelPx);
                            }
                            else
                            {
                                settled = Math.Abs(_prog - settleGoal) < 0.001 && Math.Abs(localVel) < 0.01;
                            }
                            if (settled)
                            {
                                _prog = settleGoal;
                                localVel = 0.0;
                                reachedRest = true;
                            }

                            lock (_driveLock)
                            {
                                if (_settleSeq == frameSettleSeq)
                                {
                                    _velocity = localVel;
                                }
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
                            Spring1D spring = new Spring1D(_prog, localVel);
                            spring.Step(settleGoal, SpringOmega, SpringZeta, rawDt);
                            localVel = spring.Velocity;
                            _prog = spring.Value;
                            if (_prog < 0.0) _prog = 0.0;
                            if (_prog > 1.15) _prog = 1.15;

                            bool settled;
                            if (settleGoal <= 0.0)
                            {
                                double remPx = Math.Abs(_prog) * _maxTravelPx;
                                double velPx = Math.Abs(localVel) * _maxTravelPx;
                                double closeSubPx = Math.Max(0.75, 0.75 * _dpi);
                                double closeMaxVelPx = 120.0 * Math.Max(1.0, _dpi);
                                settled = _prog <= 0.0 || (remPx <= closeSubPx && velPx <= closeMaxVelPx);
                            }
                            else
                            {
                                settled = spring.IsSettled(settleGoal);
                            }
                            if (settled)
                            {
                                _prog = settleGoal;
                                localVel = 0.0;
                                reachedRest = true;
                            }

                            lock (_driveLock)
                            {
                                if (_settleSeq == frameSettleSeq)
                                {
                                    _velocity = localVel;
                                }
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

                        long tRenderStart = watch.ElapsedTicks;
                        ApplyDwmFrame(_prog);
                        long tRenderEnd = watch.ElapsedTicks;
                        if (_perfRenderCount < PerfCap)
                        {
                            _perfRenderMs[_perfRenderCount++] = (tRenderEnd - tRenderStart) * (1000.0 / freq);
                        }
                        _perfFrameCount++;

                        byte chromeOp = ComputeChromeOpacity(_prog);
                        ExposeChromeForm cf = _chromeForm;
                        if (cf != null && _chromeBitmapReady && !_chromeContentDirty)
                        {
                            // Zero-raster fade on the anim thread, right before DwmFlush, so
                            // the chrome alpha steps in lockstep with the thumbnail frame.
                            cf.SetOpacityFast(chromeOp);
                        }
                        else if (chromeOp > 0 || reachedRest)
                        {
                            QueueChromeRedraw(false);
                        }

                        if (!isDriven && settleGoal <= 0.0)
                        {
                            double closeRemPx = Math.Abs(_prog) * _maxTravelPx;
                            double closeVelPx = Math.Abs(localVel) * _maxTravelPx;
                            double closeSubPx = Math.Max(0.75, 0.75 * _dpi);
                            double closeMaxVelPx = 120.0 * Math.Max(1.0, _dpi);
                            if (_prog <= 0.0 || (closeRemPx <= closeSubPx && closeVelPx <= closeMaxVelPx))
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

                        // Phase 0 telemetry: record the DwmFlush-to-DwmFlush interval and the
                        // DWM composition missed/dropped deltas. cFramesMissed/cFramesDropped
                        // are only valid after a second DwmGetCompositionTimingInfo call.
                        long tFlush = watch.ElapsedTicks;
                        if (_perfFlushCount < PerfCap)
                        {
                            _perfFlushMs[_perfFlushCount++] = (tFlush - lastFlushTicks) * (1000.0 / freq);
                        }
                        lastFlushTicks = tFlush;

                        ExposeNative.DWM_TIMING_INFO ti = new ExposeNative.DWM_TIMING_INFO();
                        ti.cbSize = tiStructSize;
                        if (ExposeNative.DwmGetCompositionTimingInfo(IntPtr.Zero, ref ti) == 0)
                        {
                            if (haveDwmBaseline)
                            {
                                if (ti.cFramesMissed >= lastDwmMissed)
                                {
                                    _perfDwmMissed += (ti.cFramesMissed - lastDwmMissed);
                                }
                                if (ti.cFramesDropped >= lastDwmDropped)
                                {
                                    _perfDwmDropped += (ti.cFramesDropped - lastDwmDropped);
                                }
                            }
                            lastDwmMissed = ti.cFramesMissed;
                            lastDwmDropped = ti.cFramesDropped;
                            haveDwmBaseline = true;
                        }
                    }
                }
                catch (Exception ex)
                {
                    _owner.Log("ExposeOverlay: anim thread error: " + ex.Message);
                }
                finally
                {
                    if (timerPeriodSet)
                    {
                        try { ExposeNative.timeEndPeriod(1); } catch { }
                    }
                    if (mmcssHandle != IntPtr.Zero)
                    {
                        try { ExposeNative.AvRevertMmThreadCharacteristics(mmcssHandle); } catch { }
                    }
                    long consumed = resampler.Count - baselineInSamples;
                    _perfInSamples = consumed < 0 ? 0 : consumed;
                    LogPerfSummary();
                }
            }

            // Phase 0: emit one compact per-session performance line. Idempotent: logs at most
            // once per session (AnimLoop may return from more than one code path).
            private void LogPerfSummary()
            {
                if (_perfLogged) return;
                _perfLogged = true;

                double rP50, rP95, rMax;
                ComputePercentiles(_perfRenderMs, _perfRenderCount, out rP50, out rP95, out rMax);
                double fP50, fP95, fMax;
                ComputePercentiles(_perfFlushMs, _perfFlushCount, out fP50, out fP95, out fMax);

                _owner.Log(string.Format(
                    "ExposeOverlay: perf frames={0} renderMs(p50={1:F2}/p95={2:F2}/max={3:F2}) flushMs(p50={4:F2}/p95={5:F2}/max={6:F2}) inSamples={7} dwmMissed={8} dwmDropped={9}",
                    _perfFrameCount,
                    rP50, rP95, rMax,
                    fP50, fP95, fMax,
                    _perfInSamples,
                    _perfDwmMissed,
                    _perfDwmDropped));
            }

            // Sorts a copy of the first count samples and returns the p50 / p95 / max in ms.
            // Returns zeros when count is 0. Allocates one scratch array per close (cold path).
            private static void ComputePercentiles(double[] samples, int count, out double p50, out double p95, out double max)
            {
                p50 = 0.0;
                p95 = 0.0;
                max = 0.0;
                if (count <= 0) return;
                double[] sorted = new double[count];
                Array.Copy(samples, sorted, count);
                Array.Sort(sorted);
                p50 = sorted[(int)(count * 0.50)];
                int i95 = (int)(count * 0.95);
                if (i95 >= count) i95 = count - 1;
                p95 = sorted[i95];
                max = sorted[count - 1];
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
                int snapCount = 0;
                lock (_itemsLock)
                {
                    int n = _items.Count;
                    if (_snapBuf == null || _snapBuf.Length < n)
                    {
                        _snapBuf = new DwmFrameSnap[n];
                    }
                    DwmFrameSnap[] snap = _snapBuf;
                    for (int i = 0; i < n; i++)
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

                DwmFrameSnap[] snapOut = _snapBuf;
                for (int i = 0; i < snapCount; i++)
                {
                    DwmFrameSnap it = snapOut[i];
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
                if (_hasTbCurtain && _tbCurtainForm != null && !_tbCurtainForm.IsDisposed)
                {
                    double tbSlide = SmoothStep(0.0, 0.85, p01);
                    int dx = (int)Math.Round(_tbSlideAxisX * _tbCurtainW * tbSlide);
                    int dy = (int)Math.Round(_tbSlideAxisY * _tbCurtainH * tbSlide);

                    // Zero-byte move path (single monitor / no adjacent monitor beyond the
                    // docked edge): slide the full-height strip purely by screen position with
                    // hdcSrc == NULL, uploading 0 bytes per frame. Falls through to the clipped
                    // path if the move cannot be applied (e.g. full strip not presented yet).
                    if (_tbCurtainForm.CanZeroByteMove && !_tbCurtainSuppressed && tbSlide < 1.0)
                    {
                        int moveX = _tbCurtainX + dx;
                        int moveY = _tbCurtainY + dy;
                        if (!_tbCurtainForm.MoveOnly(moveX, moveY))
                        {
                            _tbCurtainForm.UpdateSlide(moveX, moveY, _tbCurtainW, _tbCurtainH, 0, 0, 255);
                        }
                        _lastTbAlpha = 255;
                        return;
                    }
                    else if (_tbCurtainForm.CanZeroByteMove && (_tbCurtainSuppressed || tbSlide >= 1.0))
                    {
                        _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, 1, 1, 0, 0, 0);
                        _lastTbAlpha = 0;
                        return;
                    }

                    // Atomic clipped slide via UpdateLayeredWindow: shrink the visible rect at
                    // the docked edge and offset the DIB source so the strip appears to slide
                    // off-screen without ever extending past the monitor (no multi-monitor
                    // bleed, no async-move desync, no WM_PAINT storms).
                    int screenX = _tbCurtainX;
                    int screenY = _tbCurtainY;
                    int visW = _tbCurtainW;
                    int visH = _tbCurtainH;
                    int srcOffX = 0;
                    int srcOffY = 0;
                    if (_tbSlideAxisY > 0 && dy >= 0)
                    {
                        // Bottom-docked: strip slides down, top edge stays pinned.
                        visH = _tbCurtainH - dy;
                        screenY = _tbCurtainY + dy;
                        srcOffY = 0;
                    }
                    else if (_tbSlideAxisY < 0 && dy <= 0)
                    {
                        // Top-docked: strip slides up, bottom edge stays pinned.
                        int shift = -dy;
                        visH = _tbCurtainH - shift;
                        screenY = _tbCurtainY;
                        srcOffY = shift;
                    }
                    else if (_tbSlideAxisX > 0 && dx >= 0)
                    {
                        // Right-docked: strip slides right, left edge stays pinned.
                        visW = _tbCurtainW - dx;
                        screenX = _tbCurtainX + dx;
                        srcOffX = 0;
                    }
                    else if (_tbSlideAxisX < 0 && dx <= 0)
                    {
                        // Left-docked: strip slides left, right edge stays pinned.
                        int shift = -dx;
                        visW = _tbCurtainW - shift;
                        screenX = _tbCurtainX;
                        srcOffX = shift;
                    }

                    if (_tbCurtainSuppressed || tbSlide >= 1.0 || visW <= 0 || visH <= 0)
                    {
                        _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, 1, 1, 0, 0, 0);
                        _lastTbAlpha = 0;
                    }
                    else
                    {
                        _tbCurtainForm.UpdateSlide(screenX, screenY, visW, visH, srcOffX, srcOffY, 255);
                        _lastTbAlpha = 255;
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
                if (force) Interlocked.Exchange(ref _chromeRedrawForce, 1);
                // Coalesce: skip the post if one is already queued. The queued delegate
                // will observe the latest _prog / _hover / _chromeRedrawForce state.
                // Releasing _chromeRedrawQueued first, then consuming _chromeRedrawForce,
                // guarantees a concurrent QueueChromeRedraw(true) can never lose force = true.
                if (Interlocked.CompareExchange(ref _chromeRedrawQueued, 1, 0) != 0) return;
                bool posted = _owner.PostToUi(delegate
                {
                    Interlocked.Exchange(ref _chromeRedrawQueued, 0);
                    bool f = (Interlocked.Exchange(ref _chromeRedrawForce, 0) != 0);
                    RenderChromeIfNeeded(f);
                });
                if (!posted)
                {
                    // Delegate was dropped (no invoker / disposed / BeginInvoke threw):
                    // never let the coalesce guard stick at 1.
                    Interlocked.Exchange(ref _chromeRedrawQueued, 0);
                }
            }

            private void RenderChromeIfNeeded(bool force)
            {
                if (_closing || _chromeForm == null || _chromeForm.IsDisposed) return;

                double p = _prog;
                int hoverIdx = _hoverIndex;
                bool hoverClose = _hoverClose;
                int count = ActiveItemCount;

                byte currentOpacity = ComputeChromeOpacity(p);

                // Closing fast path: once the overlay is driving shut (!_driven && _goal <= 0)
                // and a chrome bitmap already exists, never re-raster the full-surface chrome
                // DIB on the way out. Fade the cached bitmap to zero with a zero-raster opacity
                // step and mark the content clean so no redraw re-rasters behind the fade.
                if (!force && _chromeBitmapReady && !_driven && _goal <= 0.0)
                {
                    _chromeForm.SetOpacityFast(currentOpacity);
                    _chromeContentDirty = false;
                    return;
                }

                // Fast path: the chrome bitmap is already rasterized at its resting
                // positions and no content (hover / close hover / icons / count) changed,
                // so a progress change is purely an opacity fade. Re-present the cached
                // bitmap at the new constant alpha with zero GDI+ clear/draw.
                if (!force && _chromeBitmapReady && !_chromeContentDirty)
                {
                    _chromeForm.SetOpacityFast(currentOpacity);
                    return;
                }

                bool contentChanged = hoverIdx != _lastRenderedHover
                    || hoverClose != _lastRenderedHoverClose
                    || _iconsLoaded != _lastRenderedIcons
                    || count != _lastRenderedCount;
                if (!force && _chromeBitmapReady && !contentChanged)
                {
                    // Nothing that affects the rasterized bitmap changed; only opacity.
                    // Clear the dirty flag so a stale _chromeContentDirty = true (set by a
                    // hover reset that did not actually change content) cannot keep forcing
                    // 49.3 MB re-rasters when the bitmap is already correct.
                    _chromeForm.SetOpacityFast(currentOpacity);
                    _chromeContentDirty = false;
                    return;
                }

                // Dirty-rect hover fast path: when ONLY the hover index / close-button hover
                // changed (icons + count unchanged, bitmap already rasterized), redraw just the
                // union of the previously-hovered and newly-hovered card chrome and upload only
                // that band via UpdateLayeredWindowIndirect prcDirty (~2 MB) instead of the
                // full 49.3 MB surface. Full re-raster is kept for initial draw / icon load /
                // window removal / count change.
                bool hoverOnlyChange = !force
                    && _chromeBitmapReady
                    && _iconsLoaded == _lastRenderedIcons
                    && count == _lastRenderedCount
                    && (hoverIdx != _lastRenderedHover || hoverClose != _lastRenderedHoverClose);
                if (hoverOnlyChange
                    && RenderHoverDirty(hoverIdx, _lastRenderedHover, hoverClose, count, p))
                {
                    _lastRenderedHover = hoverIdx;
                    _lastRenderedHoverClose = hoverClose;
                    _lastRenderedIcons = _iconsLoaded;
                    _lastRenderedCount = count;
                    _chromeContentDirty = false;
                    return;
                }

                _lastRenderedHover = hoverIdx;
                _lastRenderedHoverClose = hoverClose;
                _lastRenderedIcons = _iconsLoaded;
                _lastRenderedCount = count;

                // Full re-raster: draw every chrome element at its final resting ToRect
                // with full per-element alpha. The whole-surface constant alpha
                // (currentOpacity) performs the fade, so the bitmap itself is opacity-neutral.
                const double headerAlpha = 1.0;
                const double labelsAlpha = 1.0;
                const double ringAlpha = 1.0;

                try
                {
                using (Graphics g = _chromeForm.BeginFrame())
                {
                    if (g == null) return;
                    g.SmoothingMode = SmoothingMode.AntiAlias;
                    g.TextRenderingHint = TextRenderingHint.AntiAliasGridFit;
                    g.InterpolationMode = InterpolationMode.HighQualityBicubic;

                    DrawHeaderPill(g, headerAlpha, count);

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
                        RectangleF cardRect = it.To;

                        // Subtle resting outline for separation on bright/dark wallpapers.
                        if (!hovered)
                        {
                            DrawCardOutline(g, cardRect, ringAlpha);
                        }

                        DrawTitlePill(g, it, cardRect, labelsAlpha, hovered);
                    }

                    // Draw hovered Apple-blue glow ring & close x button on top of all other chrome.
                    if (allowHover && hoverIdx >= 0 && hoverIdx < snap.Length)
                    {
                        ExposeItem hItem = snap[hoverIdx];
                        if (!hItem.Dead && !hItem.IsBackgroundOnly)
                        {
                            RectangleF hRect = hItem.To;
                            DrawHoverGlowRing(g, hRect, ringAlpha);
                            DrawCloseButton(g, hRect, ringAlpha, hoverClose);
                        }
                    }
                }

                // Recompute the fade alpha after the (potentially slow) raster pass so the
                // presented frame reflects the latest progress, not a stale pre-draw value.
                byte finalOpacity = ComputeChromeOpacity(_prog);
                bool presented = _chromeForm.PresentFrame(_monitor.Left, _monitor.Top, finalOpacity);
                _chromeBitmapReady = presented;
                // Only mark the content clean once it actually reached the screen; a failed
                // present leaves _chromeContentDirty true so the next redraw retries cleanly.
                _chromeContentDirty = !presented;
                }
                finally
                {
                    _chromeForm.EndFrame();
                }
            }

            // Returns the padded screen-space bounds (card + title pill + hover glow + close
            // button) of one card's chrome, clamped to the monitor overlay, for dirty-rect
            // redraws. The pad covers the glow radius (~28 px * dpi) and the close disc.
            private Rectangle GetCardChromeBounds(RectangleF cardRect)
            {
                float pad = (float)(28.0 * _dpi);
                float left = cardRect.Left - pad;
                float top = cardRect.Top - pad;
                float right = cardRect.Right + pad;
                // Title pill sits below the card; include its full band plus the hover lift.
                float bottom = cardRect.Bottom + (float)((12.0 + LabelHeightDip + 10.0) * _dpi) + pad;
                // Title pill can be wider than the card; widen to the pill hit rect plus AA pad.
                float pillPad = (float)(2.0 * _dpi);
                RectangleF pill = GetTitlePillHitRect(cardRect);
                if ((pill.Left - pillPad) < left) left = pill.Left - pillPad;
                if ((pill.Right + pillPad) > right) right = pill.Right + pillPad;
                // Include close button disc inflated by 4 * _dpi.
                float closePad = (float)(4.0 * _dpi);
                RectangleF closeRect = GetCloseButtonRect(cardRect);
                if ((closeRect.Left - closePad) < left) left = closeRect.Left - closePad;
                if ((closeRect.Top - closePad) < top) top = closeRect.Top - closePad;
                if ((closeRect.Right + closePad) > right) right = closeRect.Right + closePad;
                if ((closeRect.Bottom + closePad) > bottom) bottom = closeRect.Bottom + closePad;
                int il = (int)Math.Floor(left);
                int it = (int)Math.Floor(top);
                int ir = (int)Math.Ceiling(right);
                int ib = (int)Math.Ceiling(bottom);
                if (il < 0) il = 0;
                if (it < 0) it = 0;
                if (ir > _monitor.Width) ir = _monitor.Width;
                if (ib > (_monitor.Height - 1)) ib = _monitor.Height - 1;
                if (ir <= il) ir = il + 1;
                if (ib <= it) ib = it + 1;
                return new Rectangle(il, it, ir - il, ib - it);
            }

            // Redraws only the union of the previous and new hovered cards into the cached
            // chrome bitmap and uploads that band via PresentFrameDirty. Returns false (so the
            // caller falls back to a full re-raster) when the surface or indices are unusable.
            private bool RenderHoverDirty(int newHover, int oldHover, bool hoverClose, int count, double p)
            {
                ExposeItem[] snap;
                lock (_itemsLock)
                {
                    snap = _items.ToArray();
                }
                bool allowHover = !_driven && _goal >= 0.99 && p >= 0.95;

                // Build the dirty union from whichever of the two cards are valid.
                bool haveRect = false;
                Rectangle dirty = Rectangle.Empty;
                int[] idxs = new int[] { oldHover, newHover };
                for (int k = 0; k < idxs.Length; k++)
                {
                    int idx = idxs[k];
                    if (idx < 0 || idx >= snap.Length) continue;
                    ExposeItem it = snap[idx];
                    if (it.Dead || it.IsBackgroundOnly) continue;
                    Rectangle b = GetCardChromeBounds(it.To);
                    if (!haveRect)
                    {
                        dirty = b;
                        haveRect = true;
                    }
                    else
                    {
                        dirty = Rectangle.Union(dirty, b);
                    }
                }
                if (!haveRect)
                {
                    return false;
                }

                const double labelsAlpha = 1.0;
                const double ringAlpha = 1.0;

                bool presented = false;
                try
                {
                    using (Graphics g = _chromeForm.BeginFrameDirty(dirty))
                    {
                        if (g == null) return false;
                        g.SmoothingMode = SmoothingMode.AntiAlias;
                        g.TextRenderingHint = TextRenderingHint.AntiAliasGridFit;
                        g.InterpolationMode = InterpolationMode.HighQualityBicubic;

                        // Redraw the header pill when the dirty union overlaps the top band.
                        if (dirty.Top < (int)Math.Ceiling(72.0 * _dpi))
                        {
                            DrawHeaderPill(g, 1.0, count);
                        }

                        // Single pass over every card intersecting the dirty union so
                        // intervening cards and adjacent borders stay intact and no card
                        // is double-drawn when oldHover == newHover.
                        for (int i = 0; i < snap.Length; i++)
                        {
                            ExposeItem it = snap[i];
                            if (it.Dead || it.IsBackgroundOnly) continue;
                            RectangleF cardRect = it.To;
                            if (!GetCardChromeBounds(cardRect).IntersectsWith(dirty)) continue;
                            bool hovered = allowHover && (i == newHover);
                            if (!hovered)
                            {
                                DrawCardOutline(g, cardRect, ringAlpha);
                            }
                            DrawTitlePill(g, it, cardRect, labelsAlpha, hovered);
                        }

                        // Draw the glow ring + close button on the newly hovered card last.
                        if (allowHover && newHover >= 0 && newHover < snap.Length)
                        {
                            ExposeItem hItem = snap[newHover];
                            if (!hItem.Dead && !hItem.IsBackgroundOnly)
                            {
                                RectangleF hRect = hItem.To;
                                DrawHoverGlowRing(g, hRect, ringAlpha);
                                DrawCloseButton(g, hRect, ringAlpha, hoverClose);
                            }
                        }
                    }

                    byte finalOpacity = ComputeChromeOpacity(_prog);
                    presented = _chromeForm.PresentFrameDirty(_monitor.Left, _monitor.Top, finalOpacity, dirty);
                }
                finally
                {
                    _chromeForm.EndFrame();
                }
                return presented;
            }

            // Whole-surface chrome opacity for the fade. Chrome stays invisible until the
            // overlay is ~72% open, then fades to near-full by the resting frame.
            private static byte ComputeChromeOpacity(double prog)
            {
                return (byte)Math.Round(SmoothStep(0.72, 0.98, Clamp01(prog)) * 255.0);
            }

            private static double Clamp01(double x)
            {
                if (x < 0.0) return 0.0;
                if (x > 1.0) return 1.0;
                return x;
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
                // Async icons finished loading: force a full chrome re-raster.
                _chromeContentDirty = true;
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
                    // Hover / close-button hover changed: force a full chrome re-raster.
                    _chromeContentDirty = true;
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
                long deactivateSeq = _owner._resampler.CurrentSeq;
                _owner.PostToUi(delegate
                {
                    if (_initializing || _closing || _driven || IsClosingWithPick()) return;
                    if (unchecked(Environment.TickCount - _openedTick) < 400) return;
                    IntPtr fg = ExposeNative.GetForegroundWindow();
                    if (fg == IntPtr.Zero || OwnsHandle(fg)) return;
                    _owner.Log(string.Format("ExposeOverlay: closing on deactivate (fg=0x{0:X})", fg.ToInt64()));
                    _restoreFocus = false;
                    RecordCloseResamplerSeq(deactivateSeq);
                    FinishClose();
                });
            }

            internal void PaintHostBackground(Graphics g)
            {
                // When the desktop DWM thumbnail is live it covers the host opaquely
                // (deskAlpha = 255), so the blurred backdrop is never visible. Skip the
                // multi-megapixel CPU g.DrawImage upscale entirely in that case.
                if (_hasDesktopThumb)
                {
                    return;
                }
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
                // disposed ManualResetEventSlim. Pass the close-initiation sequence so
                // late teardown never wipes pre-open Drive() samples for a newer session.
                long closeSeq = Interlocked.Read(ref _closeResamplerSeq);
                if (closeSeq < 0)
                {
                    closeSeq = _owner._resampler.CurrentSeq;
                    Interlocked.Exchange(ref _closeResamplerSeq, closeSeq);
                }
                _owner.OnSessionClosed(this, closeSeq);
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
                    //    Feature A: at p = 0.0 the captured taskbar curtain sits at alpha 255,
                    //    blocking _hostForm's unblurred _desktopThumb wallpaper strip underneath.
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

                    // 3) Refresh-rate-adaptive ~75 ms cosine dissolve at exact p = 0.0 so even
                    //    subtle DWM drop shadow fades smoothly with zero spatial shift or moving
                    //    ghost. Keep _tbCurtainForm strictly opaque (alpha 255) throughout so
                    //    _hostForm's unblurred _desktopThumb wallpaper strip cannot bleed
                    //    through the taskbar during the dissolve.
                    lock (_dwmLock)
                    {
                        if (_hostHwnd != IntPtr.Zero)
                        {
                            double dt = (_displayDt > 0.003 && _displayDt < 0.05) ? _displayDt : (1.0 / 60.0);
                            int steps = Math.Max(4, Math.Min(8, (int)Math.Round(0.075 / dt)));
                            for (int si = 1; si <= steps; si++)
                            {
                                byte alpha = (si == steps)
                                    ? (byte)0
                                    : (byte)Math.Max(1, Math.Min(254, (int)Math.Round(255.0 * 0.5 * (1.0 + Math.Cos(Math.PI * (double)si / (double)steps)))));
                                try
                                {
                                    _lastHostAlpha = alpha;
                                    ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, alpha, ExposeNative.LWA_ALPHA);
                                    ExposeNative.DwmFlush();
                                }
                                catch
                                {
                                }
                            }
                        }

                        // Only after _hostHwnd is at alpha 0 and DwmFlush() has completed,
                        // drop the curtain via UpdateLayeredWindow (alpha 0, never
                        // SetLayeredWindowAttributes) so _hostForm's wallpaper strip can
                        // never bleed through the taskbar.
                        if (_hasTbCurtain && _tbCurtainForm != null && !_tbCurtainForm.IsDisposed && _lastTbAlpha != 0)
                        {
                            try
                            {
                                _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, 1, 1, 0, 0, 0);
                                _lastTbAlpha = 0;
                                ExposeNative.DwmFlush();
                            }
                            catch
                            {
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
                                ExposeNative.DwmFlush();
                            }
                            catch
                            {
                            }
                        }

                        // Feature A: immediate abort -> drop the curtain only AFTER _hostHwnd
                        // is confirmed at alpha 0 and flushed, via UpdateLayeredWindow (alpha 0),
                        // never SetLayeredWindowAttributes.
                        if (_hasTbCurtain && _tbCurtainForm != null && !_tbCurtainForm.IsDisposed && _lastTbAlpha != 0)
                        {
                            try
                            {
                                _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, 1, 1, 0, 0, 0);
                                _lastTbAlpha = 0;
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
                ForceCloseImmediate(true);
            }

            public void ForceCloseImmediate(bool sealResamplerIfUnset)
            {
                if (_closing) return;
                _closing = true;
                _stopAnim = true;
                long closeSeq = Interlocked.Read(ref _closeResamplerSeq);
                if (closeSeq < 0 && sealResamplerIfUnset)
                {
                    closeSeq = _owner._resampler.CurrentSeq;
                    Interlocked.Exchange(ref _closeResamplerSeq, closeSeq);
                }
                _owner.OnSessionClosed(this, closeSeq);
                lock (_driveLock)
                {
                    try { _animWake.Set(); } catch (ObjectDisposedException) { }
                }

                // Stop watchdog and join _animThread BEFORE changing host alpha or
                // unregistering thumbnails so _animThread can never overwrite alpha back to 255.
                StopWatchdogAndJoinAnim();

                if (_chromeForm != null && !_chromeForm.IsDisposed)
                {
                    try { _chromeForm.Hide(); } catch { }
                }

                // Zero and flush _hostHwnd BEFORE hiding/disposing _tbCurtainForm or
                // unregistering DWM thumbnails so the wallpaper strip cannot flash.
                lock (_dwmLock)
                {
                    if (_hostHwnd != IntPtr.Zero)
                    {
                        try
                        {
                            _lastHostAlpha = 0;
                            ExposeNative.SetLayeredWindowAttributes(_hostHwnd, 0, 0, ExposeNative.LWA_ALPHA);
                            ExposeNative.DwmFlush();
                        }
                        catch
                        {
                        }
                    }

                    if (_hasTbCurtain && _tbCurtainForm != null && !_tbCurtainForm.IsDisposed && _lastTbAlpha != 0)
                    {
                        try
                        {
                            _tbCurtainForm.UpdateSlide(_tbCurtainX, _tbCurtainY, 1, 1, 0, 0, 0);
                            _lastTbAlpha = 0;
                            ExposeNative.DwmFlush();
                        }
                        catch
                        {
                        }
                    }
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
                    _tbCurtainHwnd = IntPtr.Zero;
                    _hasTbCurtain = false;
                    _tbCurtainSuppressed = false;
                    _lastTbAlpha = -1;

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

                // Reset chrome redraw coalesce + cleared-surface state so a reused session
                // slot never starts with a stuck in-flight guard or a stale cleared flag.
                Interlocked.Exchange(ref _chromeRedrawQueued, 0);
                Interlocked.Exchange(ref _chromeRedrawForce, 0);
                _chromeBitmapReady = false;
                _chromeContentDirty = false;

                _owner.ReleaseReusableForms(_hostForm, _chromeForm);
                _chromeForm = null;
                _chromeHwnd = IntPtr.Zero;
                _hostForm = null;
                _hostHwnd = IntPtr.Zero;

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
            private OverlaySession _session;

            public ExposeHostForm(string appTitle)
            {
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                TopMost = true;
                KeyPreview = true;
                DoubleBuffered = true;
                Text = (string.IsNullOrEmpty(appTitle) ? "WinExposeOverlay" : appTitle) + " Mission Control";
            }

            public void AttachSession(OverlaySession session)
            {
                _session = session;
            }

            public void DetachSession()
            {
                _session = null;
            }

            public void ConfigureForMonitor(int left, int top, int width, int height, string title)
            {
                Bounds = new Rectangle(left, top, Math.Max(1, width), Math.Max(1, height));
                if (!string.IsNullOrEmpty(title))
                {
                    Text = title;
                }
                Cursor = Cursors.Default;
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

            // When the live desktop DWM thumbnail covers the host opaquely, the WinForms
            // double-buffer back-buffer (a full-screen 32bpp copy, ~49.3 MB at 3840x2160) is
            // pure overhead: PaintHostBackground early-returns and nothing else paints. Turn
            // it off in that case to drop the hidden back-buffer allocation and blit.
            public void SetDesktopThumbDoubleBuffering(bool hasDesktopThumb)
            {
                DoubleBuffered = !hasDesktopThumb;
            }

            protected override void OnPaintBackground(PaintEventArgs e)
            {
                OverlaySession s = _session;
                if (s != null)
                {
                    s.PaintHostBackground(e.Graphics);
                }
            }

            protected override void OnMouseMove(MouseEventArgs e)
            {
                base.OnMouseMove(e);
                OverlaySession s = _session;
                if (s != null)
                {
                    s.OnHostMouseMove(e.Location);
                }
            }

            protected override void OnMouseUp(MouseEventArgs e)
            {
                base.OnMouseUp(e);
                OverlaySession s = _session;
                if (s != null)
                {
                    s.OnHostMouseUp(e);
                }
            }

            protected override bool ProcessCmdKey(ref Message msg, Keys keyData)
            {
                if (keyData == Keys.Escape || keyData == Keys.Enter)
                {
                    OverlaySession s = _session;
                    if (s != null)
                    {
                        s.OnHostKeyDown(keyData);
                        return true;
                    }
                }
                return base.ProcessCmdKey(ref msg, keyData);
            }

            protected override void OnDeactivate(EventArgs e)
            {
                base.OnDeactivate(e);
                OverlaySession s = _session;
                if (s != null)
                {
                    s.OnHostDeactivate();
                }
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

            // Zero-raster opacity fade state (see SetOpacityFast). _presentLock serializes
            // PresentFrame / SetOpacityFast against Dispose so the window handle and the
            // memory DC can never be torn down mid-present.
            private readonly object _presentLock = new object();
            private IntPtr _hwnd;
            private bool _hasPresentedBitmap;
            // Guarded by _presentLock. True only while BeginFrame/EndFrame bracket a GDI+
            // raster pass on the UI thread, so the anim thread's SetOpacityFast bails
            // instead of racing UpdateLayeredWindow against the half-drawn DIB.
            private bool _rasterizing;
            private int _lastPresentedOpacity = -1;
            private int _lastLeft, _lastTop;

            public int SurfaceWidth { get { return _width; } }
            public int SurfaceHeight { get { return _height; } }

            public void SetPositionForReuse(int left, int top)
            {
                lock (_presentLock)
                {
                    _lastLeft = left;
                    _lastTop = top;
                }
                Bounds = new Rectangle(left, top, _width, _height);
            }

            public bool PrepareForHide()
            {
                lock (_presentLock)
                {
                    bool ok = true;
                    _rasterizing = false;
                    if (_hasPresentedBitmap && _hwnd != IntPtr.Zero && _lastPresentedOpacity != 0)
                    {
                        ok = (_memDc != IntPtr.Zero) && SetOpacityFastLocked(0);
                    }
                    _hasPresentedBitmap = false;
                    _lastPresentedOpacity = -1;
                    return ok;
                }
            }

            // Pre-allocated unmanaged helper blocks for UpdateLayeredWindowIndirect, so a
            // per-frame opacity change writes only the 4-byte BLENDFUNCTION and allocates
            // zero managed memory. Allocated once in the ctor, freed in Dispose.
            private IntPtr _ulwDstPtr;
            private IntPtr _ulwSizePtr;
            private IntPtr _ulwSrcPtr;
            private IntPtr _ulwBlendPtr;
            private IntPtr _ulwDirtyPtr;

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
                AllocUlwBlocks();
            }

            private void AllocUlwBlocks()
            {
                _ulwDstPtr = Marshal.AllocHGlobal(Marshal.SizeOf(typeof(ExposeNative.POINT)));
                _ulwSizePtr = Marshal.AllocHGlobal(Marshal.SizeOf(typeof(ExposeNative.SIZE)));
                _ulwSrcPtr = Marshal.AllocHGlobal(Marshal.SizeOf(typeof(ExposeNative.POINT)));
                _ulwBlendPtr = Marshal.AllocHGlobal(Marshal.SizeOf(typeof(ExposeNative.BLENDFUNCTION)));
                _ulwDirtyPtr = Marshal.AllocHGlobal(Marshal.SizeOf(typeof(ExposeNative.RECT)));

                ExposeNative.POINT src = new ExposeNative.POINT();
                src.x = 0;
                src.y = 0;
                Marshal.StructureToPtr(src, _ulwSrcPtr, false);

                ExposeNative.SIZE sz = new ExposeNative.SIZE();
                sz.cx = _width;
                sz.cy = _height;
                Marshal.StructureToPtr(sz, _ulwSizePtr, false);

                // 1-pixel dirty rect so UpdateLayeredWindowIndirect re-presents the cached
                // bitmap at the new constant alpha without re-scanning the whole surface.
                ExposeNative.RECT dirty = new ExposeNative.RECT();
                dirty.Left = 0;
                dirty.Top = 0;
                dirty.Right = 1;
                dirty.Bottom = 1;
                Marshal.StructureToPtr(dirty, _ulwDirtyPtr, false);
            }

            protected override void OnHandleCreated(EventArgs e)
            {
                base.OnHandleCreated(e);
                _hwnd = this.Handle;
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
                lock (_presentLock)
                {
                    if (_hwnd == IntPtr.Zero || _bitmap == null) return null;
                    _rasterizing = true;
                }
                Graphics g = null;
                try
                {
                    g = Graphics.FromImage(_bitmap);
                    g.Clear(Color.Transparent);
                }
                catch
                {
                    if (g != null)
                    {
                        try { g.Dispose(); } catch { }
                    }
                    lock (_presentLock) { _rasterizing = false; }
                    throw;
                }
                return g;
            }

            // Dirty-rect raster: returns a Graphics clipped to dirtyRect with that rect cleared
            // to transparent (SourceCopy), leaving the rest of the cached bitmap intact. The
            // caller redraws only the elements inside dirtyRect, then presents via
            // PresentFrameDirty. Returns null when the surface is unavailable.
            public Graphics BeginFrameDirty(Rectangle dirtyRect)
            {
                lock (_presentLock)
                {
                    if (_hwnd == IntPtr.Zero || _bitmap == null) return null;
                    _rasterizing = true;
                }
                Graphics g = null;
                try
                {
                    g = Graphics.FromImage(_bitmap);
                    g.SetClip(dirtyRect);
                    CompositingMode prev = g.CompositingMode;
                    g.CompositingMode = CompositingMode.SourceCopy;
                    using (SolidBrush clear = new SolidBrush(Color.Transparent))
                    {
                        g.FillRectangle(clear, dirtyRect);
                    }
                    g.CompositingMode = prev;
                }
                catch
                {
                    if (g != null)
                    {
                        try { g.Dispose(); } catch { }
                    }
                    lock (_presentLock) { _rasterizing = false; }
                    throw;
                }
                return g;
            }

            // Clears the raster guard so the anim thread's SetOpacityFast can resume
            // presenting the cached bitmap. Safe to call more than once per frame.
            public void EndFrame()
            {
                lock (_presentLock) { _rasterizing = false; }
            }

            public bool PresentFrame(int x, int y, byte opacity)
            {
                lock (_presentLock)
                {
                    _rasterizing = false;
                    if (_hwnd == IntPtr.Zero || _memDc == IntPtr.Zero) return false;
                    ExposeNative.SIZE sz = new ExposeNative.SIZE { cx = _width, cy = _height };
                    ExposeNative.POINT srcPt = new ExposeNative.POINT { x = 0, y = 0 };
                    ExposeNative.POINT dstPt = new ExposeNative.POINT { x = x, y = y };
                    ExposeNative.BLENDFUNCTION blend = new ExposeNative.BLENDFUNCTION
                    {
                        BlendOp = ExposeNative.AC_SRC_OVER,
                        BlendFlags = 0,
                        SourceConstantAlpha = opacity,
                        AlphaFormat = ExposeNative.AC_SRC_ALPHA
                    };
                    bool ok = ExposeNative.UpdateLayeredWindow(_hwnd, IntPtr.Zero, ref dstPt, ref sz, _memDc, ref srcPt, 0, ref blend, ExposeNative.ULW_ALPHA);
                    if (ok)
                    {
                        _hasPresentedBitmap = true;
                        _lastPresentedOpacity = opacity;
                        _lastLeft = x;
                        _lastTop = y;
                    }
                    return ok;
                }
            }

            // Dirty-rect present: re-uploads ONLY the given dirty rectangle of the cached DIB
            // (clamped to the surface) at the current opacity via UpdateLayeredWindowIndirect.
            // Used by hover redraws so a hover change uploads ~2 MB (the affected card band)
            // instead of the full 49.3 MB surface. Falls back to a full present on failure.
            public bool PresentFrameDirty(int x, int y, byte opacity, Rectangle dirty)
            {
                lock (_presentLock)
                {
                    _rasterizing = false;
                    if (_hwnd == IntPtr.Zero || _memDc == IntPtr.Zero) return false;

                    int dl = dirty.Left;
                    int dt = dirty.Top;
                    int dr = dirty.Right;
                    int db = dirty.Bottom;
                    if (dl < 0) dl = 0;
                    if (dt < 0) dt = 0;
                    if (dr > _width) dr = _width;
                    if (db > _height) db = _height;
                    if (dr <= dl || db <= dt)
                    {
                        dl = 0; dt = 0; dr = _width; db = _height;
                    }

                    ExposeNative.POINT dst = new ExposeNative.POINT();
                    dst.x = x;
                    dst.y = y;
                    Marshal.StructureToPtr(dst, _ulwDstPtr, false);

                    ExposeNative.BLENDFUNCTION blend = new ExposeNative.BLENDFUNCTION
                    {
                        BlendOp = ExposeNative.AC_SRC_OVER,
                        BlendFlags = 0,
                        SourceConstantAlpha = opacity,
                        AlphaFormat = ExposeNative.AC_SRC_ALPHA
                    };
                    Marshal.StructureToPtr(blend, _ulwBlendPtr, false);

                    ExposeNative.RECT dr32 = new ExposeNative.RECT();
                    dr32.Left = dl;
                    dr32.Top = dt;
                    dr32.Right = dr;
                    dr32.Bottom = db;
                    Marshal.StructureToPtr(dr32, _ulwDirtyPtr, false);

                    ExposeNative.UPDATELAYEREDWINDOWINFO ulwi = new ExposeNative.UPDATELAYEREDWINDOWINFO();
                    ulwi.cbSize = Marshal.SizeOf(typeof(ExposeNative.UPDATELAYEREDWINDOWINFO));
                    ulwi.hdcDst = IntPtr.Zero;
                    ulwi.pptDst = _ulwDstPtr;
                    ulwi.psize = _ulwSizePtr;
                    ulwi.hdcSrc = _memDc;
                    ulwi.pptSrc = _ulwSrcPtr;
                    ulwi.crKey = 0;
                    ulwi.pblend = _ulwBlendPtr;
                    ulwi.dwFlags = ExposeNative.ULW_ALPHA;
                    ulwi.prcDirty = _ulwDirtyPtr;

                    bool ok;
                    try
                    {
                        ok = ExposeNative.UpdateLayeredWindowIndirect(_hwnd, ref ulwi);
                    }
                    finally
                    {
                        // Restore the 1-pixel dirty rect unconditionally so a failed call
                        // never leaves _ulwDirtyPtr stuck on a larger hover band.
                        ExposeNative.RECT one = new ExposeNative.RECT();
                        one.Left = 0; one.Top = 0; one.Right = 1; one.Bottom = 1;
                        Marshal.StructureToPtr(one, _ulwDirtyPtr, false);
                    }
                    if (ok)
                    {
                        _hasPresentedBitmap = true;
                        _lastPresentedOpacity = opacity;
                        _lastLeft = x;
                        _lastTop = y;
                    }
                    return ok;
                }
            }

            // Zero-raster opacity change: re-presents the already-rendered chrome bitmap at a
            // new constant alpha via UpdateLayeredWindowIndirect (1-pixel dirty rect, no GDI+
            // clear or re-draw). Falls back to UpdateLayeredWindow if the indirect call fails.
            // Returns false if no bitmap has been presented yet (caller should do a full render).
            public bool SetOpacityFast(byte opacity)
            {
                lock (_presentLock)
                {
                    if (_hwnd == IntPtr.Zero || _memDc == IntPtr.Zero || !_hasPresentedBitmap || _rasterizing)
                    {
                        return false;
                    }
                    if (opacity == _lastPresentedOpacity)
                    {
                        return true;
                    }
                    return SetOpacityFastLocked(opacity);
                }
            }

            private bool SetOpacityFastLocked(byte opacity)
            {
                ExposeNative.POINT dst = new ExposeNative.POINT();
                dst.x = _lastLeft;
                dst.y = _lastTop;
                Marshal.StructureToPtr(dst, _ulwDstPtr, false);

                ExposeNative.BLENDFUNCTION blend = new ExposeNative.BLENDFUNCTION
                {
                    BlendOp = ExposeNative.AC_SRC_OVER,
                    BlendFlags = 0,
                    SourceConstantAlpha = opacity,
                    AlphaFormat = ExposeNative.AC_SRC_ALPHA
                };
                Marshal.StructureToPtr(blend, _ulwBlendPtr, false);

                ExposeNative.UPDATELAYEREDWINDOWINFO ulwi = new ExposeNative.UPDATELAYEREDWINDOWINFO();
                ulwi.cbSize = Marshal.SizeOf(typeof(ExposeNative.UPDATELAYEREDWINDOWINFO));
                ulwi.hdcDst = IntPtr.Zero;
                ulwi.pptDst = _ulwDstPtr;
                ulwi.psize = _ulwSizePtr;
                ulwi.hdcSrc = _memDc;
                ulwi.pptSrc = _ulwSrcPtr;
                ulwi.crKey = 0;
                ulwi.pblend = _ulwBlendPtr;
                ulwi.dwFlags = ExposeNative.ULW_ALPHA;
                ulwi.prcDirty = _ulwDirtyPtr;

                bool ok = ExposeNative.UpdateLayeredWindowIndirect(_hwnd, ref ulwi);
                if (!ok)
                {
                    // Documented fallback: plain UpdateLayeredWindow still re-presents the
                    // cached _memDc bitmap at the new alpha with zero GDI+ re-raster.
                    ExposeNative.SIZE sz = new ExposeNative.SIZE { cx = _width, cy = _height };
                    ExposeNative.POINT srcPt = new ExposeNative.POINT { x = 0, y = 0 };
                    ExposeNative.POINT dstPt = new ExposeNative.POINT { x = _lastLeft, y = _lastTop };
                    ExposeNative.BLENDFUNCTION fb = blend;
                    ok = ExposeNative.UpdateLayeredWindow(_hwnd, IntPtr.Zero, ref dstPt, ref sz, _memDc, ref srcPt, 0, ref fb, ExposeNative.ULW_ALPHA);
                }
                if (ok)
                {
                    _lastPresentedOpacity = opacity;
                    return true;
                }
                return false;
            }

            protected override void Dispose(bool disposing)
            {
                lock (_presentLock)
                {
                    // Stop any concurrent present FIRST, before the GDI/DIB and helper
                    // pointers are released.
                    _hwnd = IntPtr.Zero;
                    _hasPresentedBitmap = false;
                    _lastPresentedOpacity = -1;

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
                    if (_ulwDstPtr != IntPtr.Zero) { Marshal.FreeHGlobal(_ulwDstPtr); _ulwDstPtr = IntPtr.Zero; }
                    if (_ulwSizePtr != IntPtr.Zero) { Marshal.FreeHGlobal(_ulwSizePtr); _ulwSizePtr = IntPtr.Zero; }
                    if (_ulwSrcPtr != IntPtr.Zero) { Marshal.FreeHGlobal(_ulwSrcPtr); _ulwSrcPtr = IntPtr.Zero; }
                    if (_ulwBlendPtr != IntPtr.Zero) { Marshal.FreeHGlobal(_ulwBlendPtr); _ulwBlendPtr = IntPtr.Zero; }
                    if (_ulwDirtyPtr != IntPtr.Zero) { Marshal.FreeHGlobal(_ulwDirtyPtr); _ulwDirtyPtr = IntPtr.Zero; }
                }
                base.Dispose(disposing);
            }
        }

        // ---- Owned Blurred Taskbar Curtain (Feature A, v2.1.4) ----

        // Tiny borderless layered window that paints the real composited (Acrylic) taskbar
        // strip captured via BitBlt, so the taskbar blur is preserved and slides out smoothly
        // instead of being stripped the instant DwmRegisterThumbnail targets Shell_TrayWnd.
        // Layered taskbar curtain backed by a top-down 32bpp premultiplied-ARGB DIBSection,
        // the same proven pattern as ExposeChromeForm. The captured taskbar strip is blitted
        // into the DIB once and every pixel's alpha byte is forced to 0xFF so AC_SRC_ALPHA
        // renders the strip pixel-exact and fully opaque. UpdateSlide() moves/clips/fades the
        // curtain through UpdateLayeredWindow only; SetLayeredWindowAttributes and async
        // SetWindowPos slides are never used on this window.
        private sealed class TbCurtainForm : Form
        {
            private readonly OverlaySession _session;
            private readonly int _width;
            private readonly int _height;
            private bool _ulwErrorLogged;
            private IntPtr _memDc;
            private IntPtr _dib;
            private IntPtr _oldObj;
            private IntPtr _bits;
            // True single-monitor (or no monitor borders the docked taskbar edge). When set,
            // the curtain can slide by pure screen position via a zero-byte UpdateLayeredWindow
            // move (hdcSrc == NULL) instead of re-uploading a clipped DIB band each frame.
            private bool _canZeroByteMove;
            // Cached window handle so UpdateSlide never touches the Handle property or
            // IsHandleCreated off the UI thread. Set on the UI thread in OnHandleCreated
            // and cleared in Dispose before the DC/DIB are released.
            private IntPtr _hwnd;

            // Last presented layered-window state, so redundant UpdateLayeredWindow calls
            // (identical geometry + alpha) are skipped.
            private int _lastX = int.MinValue;
            private int _lastY = int.MinValue;
            private int _lastW = int.MinValue;
            private int _lastH = int.MinValue;
            private int _lastSrcX = int.MinValue;
            private int _lastSrcY = int.MinValue;
            private int _lastAlpha = -1;

            // Builds the DIB directly from pre-captured top-down 32bpp BGRA pixels (alpha
            // already 0xFF), so opening never performs a blocking on-thread CAPTUREBLT.
            public TbCurtainForm(OverlaySession session, int width, int height, int[] pixels)
            {
                _session = session;
                _width = Math.Max(1, width);
                _height = Math.Max(1, height);
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                TopMost = true;
                Text = session.OwnerAppTitle + " Taskbar Curtain";
                ClientSize = new Size(_width, _height);
                CreateDibSurfaceFromPixels(pixels);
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
                // Layered window: all pixels come from UpdateLayeredWindow, never WM_PAINT.
            }

            protected override void OnHandleCreated(EventArgs e)
            {
                base.OnHandleCreated(e);
                // Cache the handle on the UI thread so UpdateSlide can present the curtain
                // without any cross-thread Handle / IsHandleCreated access.
                _hwnd = this.Handle;
            }

            // True while the DIB-backed memory surface is fully built and presentable.
            public bool IsSurfaceValid
            {
                get { return _memDc != IntPtr.Zero && _dib != IntPtr.Zero && _bits != IntPtr.Zero; }
            }

            // Builds the DIB surface from a pre-captured pixel buffer (no BitBlt / CAPTUREBLT).
            private void CreateDibSurfaceFromPixels(int[] pixels)
            {
                ExposeNative.BITMAPINFOHEADER bmi = new ExposeNative.BITMAPINFOHEADER();
                bmi.biSize = Marshal.SizeOf(typeof(ExposeNative.BITMAPINFOHEADER));
                bmi.biWidth = _width;
                bmi.biHeight = -_height; // top-down
                bmi.biPlanes = 1;
                bmi.biBitCount = 32;
                bmi.biCompression = 0;

                _dib = ExposeNative.CreateDIBSection(IntPtr.Zero, ref bmi, 0, out _bits, IntPtr.Zero, 0);
                if (_dib == IntPtr.Zero || _bits == IntPtr.Zero)
                {
                    _dib = IntPtr.Zero;
                    _bits = IntPtr.Zero;
                    return;
                }
                _memDc = ExposeNative.CreateCompatibleDC(IntPtr.Zero);
                if (_memDc == IntPtr.Zero)
                {
                    ExposeNative.DeleteObject(_dib);
                    _dib = IntPtr.Zero;
                    _bits = IntPtr.Zero;
                    return;
                }
                _oldObj = ExposeNative.SelectObject(_memDc, _dib);

                int count = _width * _height;
                if (pixels != null && pixels.Length >= count)
                {
                    Marshal.Copy(pixels, 0, _bits, count);
                }
                else
                {
                    // Abnormal fallback only: force every pixel opaque using a local buffer so
                    // normal opens (which already carry 0xFF alpha) avoid any LOH round-trip.
                    ForceOpaqueAlpha(count);
                }
            }

            private void ForceOpaqueAlpha(int count)
            {
                if (_bits == IntPtr.Zero || count <= 0) return;
                // 32bpp top-down BGRA: force every pixel's high (alpha) byte to 0xFF.
                int[] pixels = new int[count];
                Marshal.Copy(_bits, pixels, 0, count);
                for (int i = 0; i < count; i++)
                {
                    pixels[i] |= unchecked((int)0xFF000000);
                }
                Marshal.Copy(pixels, 0, _bits, count);
            }

            // Marks whether this curtain can use the zero-byte move path (no adjacent monitor
            // borders the docked taskbar edge, so the full-height strip can slide off-screen
            // by pure window position without any multi-monitor bleed).
            public void SetCanZeroByteMove(bool canMove)
            {
                _canZeroByteMove = canMove;
            }

            public bool CanZeroByteMove
            {
                get { return _canZeroByteMove; }
            }

            // Zero-byte move: slide the already-presented full-height curtain to a new screen
            // position WITHOUT re-uploading any pixels. Passes hdcSrc == NULL, psize == NULL,
            // pptSrc == NULL, pblend == NULL and dwFlags == 0 to UpdateLayeredWindow, so the
            // window content is unchanged and only pptDst is applied (0 bytes uploaded/frame).
            // Returns false when the full strip is not currently presented (caller should fall
            // back to the clipped UpdateSlide path).
            public bool MoveOnly(int screenX, int screenY)
            {
                if (_memDc == IntPtr.Zero || _hwnd == IntPtr.Zero) return false;
                // The full strip must already be presented at full size/alpha for a content-
                // preserving move to be correct.
                if (_lastW != _width || _lastH != _height || _lastAlpha != 255) return false;
                if (screenX == _lastX && screenY == _lastY) return true;
                ExposeNative.POINT dstPt = new ExposeNative.POINT { x = screenX, y = screenY };
                bool ok = ExposeNative.UpdateLayeredWindowMove(
                    _hwnd,
                    IntPtr.Zero,
                    ref dstPt,
                    IntPtr.Zero,
                    IntPtr.Zero,
                    IntPtr.Zero,
                    0,
                    IntPtr.Zero,
                    0);
                if (ok)
                {
                    _lastX = screenX;
                    _lastY = screenY;
                }
                return ok;
            }

            // Presents the curtain via UpdateLayeredWindow at the given screen position,
            // visible size, source offset, and constant alpha. Skips redundant calls.
            public void UpdateSlide(int screenX, int screenY, int visW, int visH, int srcOffX, int srcOffY, byte alpha)
            {
                if (_memDc == IntPtr.Zero || _hwnd == IntPtr.Zero) return;
                if (visW <= 0) visW = 1;
                if (visH <= 0) visH = 1;
                if (screenX == _lastX && screenY == _lastY && visW == _lastW && visH == _lastH
                    && srcOffX == _lastSrcX && srcOffY == _lastSrcY && alpha == _lastAlpha)
                {
                    return;
                }
                ExposeNative.SIZE sz = new ExposeNative.SIZE { cx = visW, cy = visH };
                ExposeNative.POINT srcPt = new ExposeNative.POINT { x = srcOffX, y = srcOffY };
                ExposeNative.POINT dstPt = new ExposeNative.POINT { x = screenX, y = screenY };
                ExposeNative.BLENDFUNCTION blend = new ExposeNative.BLENDFUNCTION
                {
                    BlendOp = 0,            // AC_SRC_OVER
                    BlendFlags = 0,
                    SourceConstantAlpha = alpha,
                    AlphaFormat = 1         // AC_SRC_ALPHA
                };
                bool ok = ExposeNative.UpdateLayeredWindow(_hwnd, IntPtr.Zero, ref dstPt, ref sz, _memDc, ref srcPt, 0, ref blend, ExposeNative.ULW_ALPHA);
                if (!ok)
                {
                    if (!_ulwErrorLogged)
                    {
                        _ulwErrorLogged = true;
                        int err = Marshal.GetLastWin32Error();
                        if (_session != null)
                        {
                            _session.LogMessage(string.Format(
                                "ExposeOverlay: TbCurtainForm.UpdateLayeredWindow failed (err={0}, pos={1},{2}, size={3}x{4}, alpha={5})",
                                err, screenX, screenY, visW, visH, alpha));
                        }
                    }
                    return;
                }
                _lastX = screenX;
                _lastY = screenY;
                _lastW = visW;
                _lastH = visH;
                _lastSrcX = srcOffX;
                _lastSrcY = srcOffY;
                _lastAlpha = alpha;
            }

            protected override void Dispose(bool disposing)
            {
                // Clear the cached handle first so any late UpdateSlide bails before the
                // DC/DIB are released.
                _hwnd = IntPtr.Zero;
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
                _bits = IntPtr.Zero;
                base.Dispose(disposing);
            }
        }

        // ---- Self-Contained Win32 / DWM / GDI P/Invokes ----

        private static class ExposeNative
        {
            // Multimedia Class Scheduler Service + high-resolution timer (opt-in, degrade
            // gracefully if the OS lacks them). Scoped to the live animation lifetime only.
            [DllImport("avrt.dll", CharSet = CharSet.Unicode, SetLastError = true)]
            public static extern IntPtr AvSetMmThreadCharacteristicsW(string taskName, ref uint taskIndex);

            [DllImport("avrt.dll", SetLastError = true)]
            [return: MarshalAs(UnmanagedType.Bool)]
            public static extern bool AvRevertMmThreadCharacteristics(IntPtr avrtHandle);

            [DllImport("winmm.dll")]
            public static extern uint timeBeginPeriod(uint uPeriod);

            [DllImport("winmm.dll")]
            public static extern uint timeEndPeriod(uint uPeriod);

            public const int GWL_EXSTYLE = -20;
            public const int WS_EX_TRANSPARENT = 0x00000020;
            public const int WS_EX_TOOLWINDOW = 0x00000080;
            public const int WS_EX_APPWINDOW = 0x00040000;
            public const int WS_EX_TOPMOST = 0x00000008;
            public const int WS_EX_LAYERED = 0x00080000;
            public const int WS_EX_NOACTIVATE = 0x08000000;

            public const uint LWA_ALPHA = 2;
            public const uint ULW_ALPHA = 2;
            public const byte AC_SRC_OVER = 0;
            public const byte AC_SRC_ALPHA = 1;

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
            public const int GWLP_HWNDPARENT = -8;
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

            // UPDATELAYEREDWINDOWINFO (Win32, x64 = 80 bytes). The POINT/SIZE/BLENDFUNCTION/RECT
            // members are passed as pre-pinned unmanaged pointers (IntPtr) so the ChromeForm
            // allocates them once and writes only the 4-byte BLENDFUNCTION on an opacity change:
            // zero per-frame managed allocation and the exact native ABI layout.
            [StructLayout(LayoutKind.Sequential)]
            public struct UPDATELAYEREDWINDOWINFO
            {
                public int cbSize;
                public IntPtr hdcDst;
                public IntPtr pptDst;
                public IntPtr psize;
                public IntPtr hdcSrc;
                public IntPtr pptSrc;
                public uint crKey;
                public IntPtr pblend;
                public uint dwFlags;
                public IntPtr prcDirty;
            }

            // dwmapi.h wraps DWM_TIMING_INFO in <pshpack1.h> (Pack = 1). Field widths follow
            // the documented layout: cbSize is UINT32 (4B); UNSIGNED_RATIO is two UINT32 (8B);
            // QPC_TIME and DWM_FRAME_COUNT are ULONGLONG (8B); plain UINT fields are 4B.
            // cbSize must be set to Marshal.SizeOf(typeof(DWM_TIMING_INFO)) before the call.
            [StructLayout(LayoutKind.Sequential, Pack = 1)]
            public struct DWM_TIMING_INFO
            {
                public int cbSize;
                public uint rateRefreshNumerator;
                public uint rateRefreshDenominator;
                public ulong qpcRefreshPeriod;
                public uint rateComposeNumerator;
                public uint rateComposeDenominator;
                public ulong qpcVBlank;
                public ulong cRefresh;
                public uint cDXRefresh;
                public ulong qpcCompose;
                public ulong cFrame;
                public uint cDXPresent;
                public ulong cRefreshFrame;
                public ulong cFrameSubmitted;
                public uint cDXPresentSubmitted;
                public ulong cFrameConfirmed;
                public uint cDXPresentConfirmed;
                public ulong cRefreshConfirmed;
                public uint cDXRefreshConfirmed;
                public ulong cFramesLate;
                public uint cFramesOutstanding;
                public ulong cFrameDisplayed;
                public ulong qpcFrameDisplayed;
                public ulong cRefreshFrameDisplayed;
                public ulong cFrameComplete;
                public ulong qpcFrameComplete;
                public ulong cFramePending;
                public ulong qpcFramePending;
                public ulong cFramesDisplayed;
                public ulong cFramesComplete;
                public ulong cFramesPending;
                public ulong cFramesAvailable;
                public ulong cFramesDropped;
                public ulong cFramesMissed;
                public ulong cRefreshNextDisplayed;
                public ulong cRefreshNextPresented;
                public ulong cRefreshesDisplayed;
                public ulong cRefreshesPresented;
                public ulong cRefreshStarted;
                public ulong cPixelsReceived;
                public ulong cPixelsDrawn;
                public ulong cBuffersEmpty;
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

            [DllImport("dwmapi.dll")]
            public static extern int DwmGetCompositionTimingInfo(IntPtr hwnd, ref DWM_TIMING_INFO pTimingInfo);

            [DllImport("dwmapi.dll")]
            public static extern int DwmIsCompositionEnabled([MarshalAs(UnmanagedType.Bool)] out bool pfEnabled);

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

            [DllImport("user32.dll", SetLastError = true)]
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

            // Zero-copy move overload: with hdcSrc == NULL, psize == NULL, pptSrc == NULL,
            // pblend == NULL and dwFlags == 0, the window content is unchanged and only the
            // screen position (pptDst) is applied, so no bitmap bytes are uploaded per frame.
            [DllImport("user32.dll", EntryPoint = "UpdateLayeredWindow")]
            public static extern bool UpdateLayeredWindowMove(
                IntPtr hwnd,
                IntPtr hdcDst,
                ref POINT pptDst,
                IntPtr psize,
                IntPtr hdcSrc,
                IntPtr pptSrc,
                uint crKey,
                IntPtr pblend,
                uint dwFlags);

            [DllImport("user32.dll", SetLastError = true)]
            public static extern bool UpdateLayeredWindowIndirect(IntPtr hwnd, ref UPDATELAYEREDWINDOWINFO pULWInfo);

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

            [DllImport("user32.dll", EntryPoint = "SetWindowLongPtrW")]
            public static extern IntPtr SetWindowLongPtr(IntPtr hWnd, int nIndex, IntPtr dwNewLong);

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
