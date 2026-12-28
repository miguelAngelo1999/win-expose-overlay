// DesktopSwitchOverlay.cs
// Shared 1:1 continuous horizontal virtual-desktop switching overlay (WinExposeOverlay).
// Used by both WinMouseFix and WinTrackpadFix.
// Pure C# 5.0 / .NET Framework 4.8 (csc.exe, zero NuGet, zero unsafe code).
//
// The app title (worker thread names) is parameterized via the
// (Action<string> log, string appTitle) constructor overload.
//
// Mirrors ExposeOverlay.cs's architecture: a dedicated STA UI thread owning a
// borderless layered WinForms host, a lock-free Interlocked Drive() path so the
// input parser thread never blocks, and a ManualResetEventSlim + Stopwatch
// animation loop that follows the finger 1:1 while driven then runs a critically
// damped spring to settle on release. Unlike ExposeOverlay (which composites live
// DWM thumbnails), this overlay snaps GDI BitBlt bitmaps of the current / neighbour
// desktops and slides them horizontally behind an opaque curtain so Windows' native
// virtual-desktop animation never flashes through.

using Microsoft.Win32;
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Runtime.InteropServices;
using System.Threading;
using System.Windows.Forms;

namespace WinExposeOverlay
{
    public sealed class DesktopSwitchOverlay : IDisposable
    {
        private const double CommitDistance = 0.35;
        private const double FlickVelocity = 0.90;
        private const double MaxAbsDrive = 1.18;
        private const double MaxAbsReleaseVelocity = 4.5;
        private const double SpringOmega = 20.0;
        private const double SpringZeta = 1.0;
        private const int MaxSlots = 8;
        private const int CommitWaitMs = 170;

        private readonly Action<string> _log;
        private readonly string _appTitle;

        internal string AppTitle
        {
            get { return _appTitle; }
        }

        private readonly object _lifecycleLock = new object();
        private readonly ManualResetEventSlim _uiReady = new ManualResetEventSlim(false);
        private Thread _uiThread;
        private ApplicationContext _appContext;
        private Control _invoker;
        private volatile bool _disposed;
        private volatile bool _isOpen;

        // Latest drag request (lock-free so the input thread never blocks on Drive()).
        private long _pendingDriveBits = BitConverter.DoubleToInt64Bits(0.0);
        private long _driveSeq;

        private volatile Session _session;

        // LRU snapshot cache keyed by desktop key string (GUID hex when the virtual
        // desktop registry state is readable, else the fallback slot integer as text),
        // so snapshots never drift onto the wrong desktop. Owned on the STA thread.
        private readonly Dictionary<string, SlotSnapshot> _slotSnapshots = new Dictionary<string, SlotSnapshot>();
        private int _currentSlot;
        private int _cacheMonW;
        private int _cacheMonH;

        // ---- Registry-backed virtual desktop state (read-only, best effort) ----

        private static bool ReadVirtualDesktopState(out Guid currentId, out Guid[] allIds)
        {
            currentId = Guid.Empty;
            allIds = null;
            try
            {
                using (RegistryKey key = Registry.CurrentUser.OpenSubKey(
                    "Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\VirtualDesktops"))
                {
                    if (key == null)
                    {
                        return false;
                    }

                    byte[] curBytes = key.GetValue("CurrentVirtualDesktop") as byte[];
                    byte[] allBytes = key.GetValue("VirtualDesktopIDs") as byte[];
                    if (curBytes == null || curBytes.Length != 16)
                    {
                        return false;
                    }
                    if (allBytes == null || allBytes.Length < 16 || (allBytes.Length % 16) != 0)
                    {
                        return false;
                    }

                    currentId = new Guid(curBytes);
                    int count = allBytes.Length / 16;
                    Guid[] ids = new Guid[count];
                    byte[] tmp = new byte[16];
                    for (int i = 0; i < count; i++)
                    {
                        Array.Copy(allBytes, i * 16, tmp, 0, 16);
                        ids[i] = new Guid(tmp);
                    }
                    allIds = ids;
                    return true;
                }
            }
            catch (Exception)
            {
                currentId = Guid.Empty;
                allIds = null;
                return false;
            }
        }

        // Resolve the stable cache key and edge availability for the current desktop.
        // Returns the GUID hex key and whether left/right neighbours exist when the
        // registry state is readable; otherwise falls back to the slot integer string
        // and leaves both edges available (slot-counter behaviour).
        private void ResolveDesktopKeyAndEdges(int slot, out string key, out string leftKey, out string rightKey, out bool hasLeft, out bool hasRight, out bool guidKnown, out Guid currentId)
        {
            Guid cur;
            Guid[] all;
            if (ReadVirtualDesktopState(out cur, out all) && all != null && all.Length > 0)
            {
                int idx = -1;
                for (int i = 0; i < all.Length; i++)
                {
                    if (all[i] == cur)
                    {
                        idx = i;
                        break;
                    }
                }
                if (idx >= 0)
                {
                    key = cur.ToString("N");
                    hasLeft = idx > 0;
                    hasRight = idx < all.Length - 1;
                    leftKey = hasLeft ? all[idx - 1].ToString("N") : null;
                    rightKey = hasRight ? all[idx + 1].ToString("N") : null;
                    guidKnown = true;
                    currentId = cur;
                    return;
                }
            }

            key = slot.ToString(System.Globalization.CultureInfo.InvariantCulture);
            leftKey = (slot - 1).ToString(System.Globalization.CultureInfo.InvariantCulture);
            rightKey = (slot + 1).ToString(System.Globalization.CultureInfo.InvariantCulture);
            hasLeft = true;
            hasRight = true;
            guidKnown = false;
            currentId = Guid.Empty;
        }

        public DesktopSwitchOverlay(Action<string> log)
            : this(log, "WinExposeOverlay")
        {
        }

        public DesktopSwitchOverlay(Action<string> log, string appTitle)
        {
            _log = log;
            string title = appTitle == null ? null : appTitle.Trim();
            _appTitle = string.IsNullOrEmpty(title) ? "WinExposeOverlay" : title;
            StartUiThread();
        }

        public bool IsOpen
        {
            get { return _isOpen && !_disposed; }
        }

        // ---- Pure testable decision helpers ----

        public static int DecideCommitDirection(double progressSigned, double velocityProgressPerSec)
        {
            double p = progressSigned;
            double v = velocityProgressPerSec;
            if (double.IsNaN(p) || double.IsInfinity(p)) p = 0.0;
            if (double.IsNaN(v) || double.IsInfinity(v)) v = 0.0;

            // macOS feel: a committed drag (past CommitDistance) holds its direction
            // unless the finger is flicking hard the OTHER way (>= 1.4x FlickVelocity),
            // in which case the gesture cancels to 0 rather than flipping to the
            // opposite desktop. A plain flick past FlickVelocity commits in its own
            // direction when the drag has not already committed the opposite way.
            if (p >= CommitDistance)
            {
                return v <= -FlickVelocity * 1.4 ? 0 : 1;
            }
            if (p <= -CommitDistance)
            {
                return v >= FlickVelocity * 1.4 ? 0 : -1;
            }
            if (v >= FlickVelocity)
            {
                return 1;
            }
            if (v <= -FlickVelocity)
            {
                return -1;
            }
            return 0;
        }

        public static double ApplyRubberband(double rawProgress)
        {
            if (double.IsNaN(rawProgress) || double.IsInfinity(rawProgress))
            {
                return 0.0;
            }
            double a = Math.Abs(rawProgress);
            if (a <= 1.0)
            {
                return rawProgress;
            }
            double sign = rawProgress < 0.0 ? -1.0 : 1.0;
            double resist = 1.0 + 0.18 * (1.0 - Math.Exp(-(a - 1.0) * 3.0));
            return sign * resist;
        }

        // ---- Public API ----

        public bool BeginDrag()
        {
            if (_disposed || _isOpen)
            {
                return false;
            }

            if (!EnsureUiReady(2000))
            {
                Log("DesktopSwitchOverlay: UI thread not ready for BeginDrag");
                return false;
            }

            bool started = false;
            if (Thread.CurrentThread == _uiThread)
            {
                started = BeginInternal();
            }
            else
            {
                Control inv = _invoker;
                if (inv == null || inv.IsDisposed)
                {
                    Log("DesktopSwitchOverlay: invoker unavailable for BeginDrag");
                    return false;
                }
                try
                {
                    inv.Invoke(new Action(delegate
                    {
                        started = BeginInternal();
                    }));
                }
                catch (Exception ex)
                {
                    Log("DesktopSwitchOverlay: BeginDrag failed: " + ex.Message);
                    return false;
                }
            }
            return started;
        }

        public void Drive(double progressSigned)
        {
            if (_disposed || !_isOpen)
            {
                return;
            }
            if (double.IsNaN(progressSigned) || double.IsInfinity(progressSigned))
            {
                return;
            }

            double clamped = progressSigned;
            if (clamped < -MaxAbsDrive) clamped = -MaxAbsDrive;
            if (clamped > MaxAbsDrive) clamped = MaxAbsDrive;

            Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(clamped));
            Interlocked.Increment(ref _driveSeq);

            Session s = _session;
            if (s != null)
            {
                s.WakeAnim();
            }
        }

        public void EndDrag(double velocityProgressPerSec)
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

            double vel = v;
            PostToUi(delegate
            {
                Session s = _session;
                if (s == null || s.Closing) return;
                double latest = BitConverter.Int64BitsToDouble(Interlocked.Read(ref _pendingDriveBits));
                s.SetDriveTarget(latest);
                double resisted = s.ApplyEdgeResistanceFor(latest);
                int dir = DecideCommitDirection(resisted, vel);
                s.Settle(dir, vel);
            });
        }

        public void Cancel()
        {
            if (_disposed || !_isOpen)
            {
                return;
            }
            PostToUi(delegate
            {
                Session s = _session;
                if (s != null && !s.Closing)
                {
                    s.Settle(0, 0.0);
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
            _uiThread.Name = _appTitle + "DesktopSwitchOverlay";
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
                Log("DesktopSwitchOverlay: UI thread error: " + ex.Message);
                _uiReady.Set();
            }
            finally
            {
                ForceCleanupSession();
                DisposeSlotCache();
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
            DisposeSlotCache();
            if (_appContext != null)
            {
                _appContext.ExitThread();
            }
        }

        private void ForceCleanupSession()
        {
            Session s = _session;
            _session = null;
            _isOpen = false;
            if (s != null)
            {
                s.ForceCloseImmediate();
            }
        }

        private void DisposeSlotCache()
        {
            foreach (KeyValuePair<string, SlotSnapshot> kv in _slotSnapshots)
            {
                if (kv.Value != null)
                {
                    kv.Value.Dispose();
                }
            }
            _slotSnapshots.Clear();
        }

        private void Log(string message)
        {
            if (_log != null)
            {
                try { _log(message); } catch { }
            }
        }

        private void OnSessionClosed(Session closedSession)
        {
            if (_session == closedSession)
            {
                _session = null;
                _isOpen = false;
            }
        }

        // ---- Session Start ----

        private bool BeginInternal()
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

            Session session = null;
            try
            {
                Rectangle bounds = Screen.FromPoint(Cursor.Position).Bounds;
                int monW = Math.Max(1, bounds.Width);
                int monH = Math.Max(1, bounds.Height);

                if (monW != _cacheMonW || monH != _cacheMonH)
                {
                    DisposeSlotCache();
                    _cacheMonW = monW;
                    _cacheMonH = monH;
                }

                double dpiScale = GetDpiScale(bounds);
                Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(0.0));

                session = new Session(this, bounds, dpiScale, _currentSlot);
                if (!session.InitializeAndShow())
                {
                    session.ForceCloseImmediate();
                    session = null;
                    return false;
                }

                _session = session;
                session = null;
                _isOpen = true;
                Log(string.Format(
                    "DesktopSwitchOverlay: opened ({0}x{1} @ {2:F0}% DPI, slot={3})",
                    monW, monH, dpiScale * 100.0, _currentSlot));
                return true;
            }
            catch (Exception ex)
            {
                Log("DesktopSwitchOverlay: BeginInternal exception: " + ex.ToString());
                if (session != null)
                {
                    try { session.ForceCloseImmediate(); } catch { }
                    session = null;
                }
                ForceCleanupSession();
                return false;
            }
        }

        private static double GetDpiScale(Rectangle bounds)
        {
            try
            {
                DesktopSwitchNative.POINT pt;
                pt.x = bounds.Left + bounds.Width / 2;
                pt.y = bounds.Top + bounds.Height / 2;
                IntPtr hMon = DesktopSwitchNative.MonitorFromPoint(pt, DesktopSwitchNative.MONITOR_DEFAULTTONEAREST);
                if (hMon != IntPtr.Zero)
                {
                    uint dx = 0, dy = 0;
                    if (DesktopSwitchNative.GetDpiForMonitor(hMon, DesktopSwitchNative.MDT_EFFECTIVE_DPI, out dx, out dy) == 0
                        && dx >= 72 && dx <= 480)
                    {
                        return dx / 96.0;
                    }
                }
            }
            catch
            {
            }
            return 1.0;
        }

        // ---- Slot snapshot cache (BitBlt copies of each desktop) ----

        private sealed class SlotSnapshot : IDisposable
        {
            public IntPtr Dc;
            public IntPtr Bmp;
            public IntPtr OldBmp;

            public void Dispose()
            {
                if (Dc != IntPtr.Zero)
                {
                    if (OldBmp != IntPtr.Zero)
                    {
                        DesktopSwitchNative.SelectObject(Dc, OldBmp);
                        OldBmp = IntPtr.Zero;
                    }
                    DesktopSwitchNative.DeleteDC(Dc);
                    Dc = IntPtr.Zero;
                }
                if (Bmp != IntPtr.Zero)
                {
                    DesktopSwitchNative.DeleteObject(Bmp);
                    Bmp = IntPtr.Zero;
                }
            }
        }

        private void StoreSnapshot(string key, string currentKey, SlotSnapshot snap)
        {
            if (snap == null || key == null) return;
            SlotSnapshot existing;
            if (_slotSnapshots.TryGetValue(key, out existing) && existing != null)
            {
                existing.Dispose();
            }
            _slotSnapshots[key] = snap;

            if (_slotSnapshots.Count > MaxSlots)
            {
                string evictKey = null;
                foreach (KeyValuePair<string, SlotSnapshot> kv in _slotSnapshots)
                {
                    if (kv.Key != key && kv.Key != currentKey)
                    {
                        evictKey = kv.Key;
                        break;
                    }
                }
                if (evictKey == null)
                {
                    foreach (KeyValuePair<string, SlotSnapshot> kv in _slotSnapshots)
                    {
                        if (kv.Key != key)
                        {
                            evictKey = kv.Key;
                            break;
                        }
                    }
                }
                if (evictKey != null)
                {
                    SlotSnapshot evict;
                    if (_slotSnapshots.TryGetValue(evictKey, out evict) && evict != null)
                    {
                        evict.Dispose();
                    }
                    _slotSnapshots.Remove(evictKey);
                }
            }
        }

        private SlotSnapshot GetSnapshot(string key)
        {
            if (key == null) return null;
            SlotSnapshot snap;
            if (_slotSnapshots.TryGetValue(key, out snap))
            {
                return snap;
            }
            return null;
        }

        // ---- Critically Damped Spring (adapted from ExposeOverlay/MacDock, MIT) ----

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
                return Math.Abs(target - Value) < 0.0015 && Math.Abs(Velocity) < 0.015;
            }
        }

        // ---- Active Session (host form + offscreen backbuffer + anim thread) ----

        private sealed class Session
        {
            private readonly DesktopSwitchOverlay _owner;
            private readonly Rectangle _bounds;
            private readonly double _dpi;
            private int _slot;

            // Registry-backed desktop identity + edge availability (resolved on open).
            private string _desktopKey;
            private bool _hasLeftDesktop = true;
            private bool _hasRightDesktop = true;
            private bool _guidKnown;
            private Guid _startDesktopGuid = Guid.Empty;

            private HostForm _hostForm;
            private IntPtr _hostHwnd;

            private IntPtr _curDc, _curBmp, _curOldBmp;
            private IntPtr _leftDc, _leftBmp, _leftOldBmp;
            private IntPtr _rightDc, _rightBmp, _rightOldBmp;

            private IntPtr _backDc, _backBmp, _backOldBmp;

            private readonly int _monW;
            private readonly int _monH;
            private readonly int _gap;

            private readonly object _driveLock = new object();
            private readonly ManualResetEventSlim _animWake = new ManualResetEventSlim(false);
            private Thread _animThread;
            private volatile bool _animActive;
            private volatile bool _stopAnim;
            private volatile bool _driven;
            private volatile bool _closing;
            private long _lastAnimDriveSeq;
            private int _settleSeq;
            private int _lastAnimSettleSeq;
            private double _prog;
            private double _target;
            private double _goal;
            private double _velocity;
            private int _commitDir;
            private bool _settling;

            public bool Closing
            {
                get { return _closing; }
            }

            public Session(DesktopSwitchOverlay owner, Rectangle bounds, double dpi, int startSlot)
            {
                _owner = owner;
                _bounds = bounds;
                _dpi = dpi <= 0 ? 1.0 : dpi;
                _slot = startSlot;
                _monW = Math.Max(1, bounds.Width);
                _monH = Math.Max(1, bounds.Height);
                _gap = Math.Max(12, (int)Math.Round(18.0 * _dpi));
                _lastAnimDriveSeq = Interlocked.Read(ref owner._driveSeq);
                _prog = 0.0;
                _target = 0.0;
                _goal = 0.0;
            }

            public bool InitializeAndShow()
            {
                IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
                if (screenDc == IntPtr.Zero)
                {
                    return false;
                }
                try
                {
                    _curDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                    _curBmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, _monW, _monH);
                    if (_curDc == IntPtr.Zero || _curBmp == IntPtr.Zero)
                    {
                        return false;
                    }
                    _curOldBmp = DesktopSwitchNative.SelectObject(_curDc, _curBmp);
                    DesktopSwitchNative.BitBlt(
                        _curDc, 0, 0, _monW, _monH,
                        screenDc, _bounds.Left, _bounds.Top,
                        DesktopSwitchNative.SRCCOPY | DesktopSwitchNative.CAPTUREBLT);

                    string leftKey;
                    string rightKey;
                    _owner.ResolveDesktopKeyAndEdges(
                        _slot, out _desktopKey, out leftKey, out rightKey,
                        out _hasLeftDesktop, out _hasRightDesktop, out _guidKnown, out _startDesktopGuid);

                    SlotSnapshot curCopy = CopyDc(screenDc, _curDc, _monW, _monH);
                    _owner.StoreSnapshot(_desktopKey, _desktopKey, curCopy);

                    _backDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                    _backBmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, _monW, _monH);
                    if (_backDc == IntPtr.Zero || _backBmp == IntPtr.Zero)
                    {
                        return false;
                    }
                    _backOldBmp = DesktopSwitchNative.SelectObject(_backDc, _backBmp);

                    // Never build a neighbour toward a non-existent edge: leaving the
                    // DC at IntPtr.Zero means RenderAtProgress paints no fake desktop.
                    if (_hasLeftDesktop)
                    {
                        BuildNeighbour(screenDc, leftKey, false, out _leftDc, out _leftBmp, out _leftOldBmp);
                    }
                    if (_hasRightDesktop)
                    {
                        BuildNeighbour(screenDc, rightKey, true, out _rightDc, out _rightBmp, out _rightOldBmp);
                    }
                }
                finally
                {
                    DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
                }

                _hostForm = new HostForm(_owner.AppTitle);
                _hostForm.Bounds = new Rectangle(-32000, -32000, _monW, _monH);
                _hostHwnd = _hostForm.Handle;

                int noRound = DesktopSwitchNative.DWMWCP_DONOTROUND;
                DesktopSwitchNative.DwmSetWindowAttributeInt(
                    _hostHwnd, DesktopSwitchNative.DWMWA_WINDOW_CORNER_PREFERENCE, ref noRound, 4);

                RenderAtProgress(0.0);

                DesktopSwitchNative.SetLayeredWindowAttributes(
                    _hostHwnd, 0, 255, DesktopSwitchNative.LWA_ALPHA);

                DesktopSwitchNative.ShowWindow(_hostHwnd, DesktopSwitchNative.SW_SHOWNOACTIVATE);
                DesktopSwitchNative.SetWindowPos(
                    _hostHwnd,
                    DesktopSwitchNative.HWND_TOPMOST,
                    _bounds.Left,
                    _bounds.Top,
                    _monW,
                    _monH,
                    DesktopSwitchNative.SWP_NOACTIVATE | DesktopSwitchNative.SWP_SHOWWINDOW);
                DesktopSwitchNative.BringWindowToTop(_hostHwnd);

                RenderAtProgress(0.0);

                _stopAnim = false;
                lock (_driveLock)
                {
                    _animActive = true;
                }
                _animThread = new Thread(AnimLoop);
                _animThread.IsBackground = true;
                _animThread.Name = _owner.AppTitle + "DesktopSwitchAnim";
                _animThread.Priority = ThreadPriority.AboveNormal;
                _animThread.Start();
                return true;
            }

            private static SlotSnapshot CopyDc(IntPtr screenDc, IntPtr srcDc, int w, int h)
            {
                IntPtr memDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                IntPtr bmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, w, h);
                if (memDc == IntPtr.Zero || bmp == IntPtr.Zero)
                {
                    if (bmp != IntPtr.Zero) DesktopSwitchNative.DeleteObject(bmp);
                    if (memDc != IntPtr.Zero) DesktopSwitchNative.DeleteDC(memDc);
                    return null;
                }
                SlotSnapshot copy = new SlotSnapshot();
                copy.Dc = memDc;
                copy.Bmp = bmp;
                copy.OldBmp = DesktopSwitchNative.SelectObject(memDc, bmp);
                DesktopSwitchNative.BitBlt(memDc, 0, 0, w, h, srcDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                return copy;
            }

            private void BuildNeighbour(IntPtr screenDc, string neighbourKey, bool rightSide,
                out IntPtr dc, out IntPtr bmp, out IntPtr oldBmp)
            {
                dc = IntPtr.Zero;
                bmp = IntPtr.Zero;
                oldBmp = IntPtr.Zero;

                dc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                bmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, _monW, _monH);
                if (dc == IntPtr.Zero || bmp == IntPtr.Zero)
                {
                    if (bmp != IntPtr.Zero) { DesktopSwitchNative.DeleteObject(bmp); bmp = IntPtr.Zero; }
                    if (dc != IntPtr.Zero) { DesktopSwitchNative.DeleteDC(dc); dc = IntPtr.Zero; }
                    return;
                }
                oldBmp = DesktopSwitchNative.SelectObject(dc, bmp);

                SlotSnapshot cached = _owner.GetSnapshot(neighbourKey);
                if (cached != null && cached.Dc != IntPtr.Zero)
                {
                    DesktopSwitchNative.BitBlt(dc, 0, 0, _monW, _monH, cached.Dc, 0, 0, DesktopSwitchNative.SRCCOPY);
                }
                else
                {
                    PaintPlaceholder(dc, rightSide);
                }
            }

            // Draw a crisp dark-frosted placeholder once into the neighbour DC.
            private void PaintPlaceholder(IntPtr dc, bool rightSide)
            {
                using (Graphics g = Graphics.FromHdc(dc))
                {
                    using (LinearGradientBrush grad = new LinearGradientBrush(
                        new Rectangle(0, 0, _monW, _monH),
                        Color.FromArgb(22, 22, 30),
                        Color.FromArgb(10, 10, 15),
                        LinearGradientMode.Vertical))
                    {
                        g.FillRectangle(grad, 0, 0, _monW, _monH);
                    }

                    g.SmoothingMode = SmoothingMode.AntiAlias;
                    g.TextRenderingHint = System.Drawing.Text.TextRenderingHint.ClearTypeGridFit;
                    string label = rightSide ? "Desktop \u2192" : "Desktop \u2190";
                    float fontPx = (float)(34.0 * _dpi);
                    using (Font font = new Font("Segoe UI", fontPx, FontStyle.Regular, GraphicsUnit.Pixel))
                    using (SolidBrush text = new SolidBrush(Color.FromArgb(210, 235, 235, 240)))
                    {
                        SizeF sz = g.MeasureString(label, font);
                        float x = (_monW - sz.Width) * 0.5f;
                        float y = (_monH - sz.Height) * 0.5f;
                        g.DrawString(label, font, text, x, y);
                    }
                }
            }

            // ---- Per-frame paint ----

            private void RenderAtProgress(double p)
            {
                if (_backDc == IntPtr.Zero || _hostHwnd == IntPtr.Zero)
                {
                    return;
                }

                using (Graphics g = Graphics.FromHdc(_backDc))
                {
                    using (SolidBrush bg = new SolidBrush(Color.FromArgb(0x0B, 0x0B, 0x0F)))
                    {
                        g.FillRectangle(bg, 0, 0, _monW, _monH);
                    }
                }

                int stride = _monW + _gap;
                int offsetX = (int)Math.Round(-p * stride);

                if (p > 0.001)
                {
                    DesktopSwitchNative.BitBlt(_backDc, offsetX, 0, _monW, _monH, _curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    if (_rightDc != IntPtr.Zero)
                    {
                        DesktopSwitchNative.BitBlt(_backDc, offsetX + stride, 0, _monW, _monH, _rightDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    }
                }
                else if (p < -0.001)
                {
                    DesktopSwitchNative.BitBlt(_backDc, offsetX, 0, _monW, _monH, _curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    if (_leftDc != IntPtr.Zero)
                    {
                        DesktopSwitchNative.BitBlt(_backDc, offsetX - stride, 0, _monW, _monH, _leftDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    }
                }
                else
                {
                    DesktopSwitchNative.BitBlt(_backDc, 0, 0, _monW, _monH, _curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                }

                IntPtr winDc = DesktopSwitchNative.GetDC(_hostHwnd);
                if (winDc != IntPtr.Zero)
                {
                    try
                    {
                        DesktopSwitchNative.BitBlt(winDc, 0, 0, _monW, _monH, _backDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    }
                    finally
                    {
                        DesktopSwitchNative.ReleaseDC(_hostHwnd, winDc);
                    }
                }
            }

            // ---- Drive / Settle plumbing ----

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

            // macOS edge rubberband: when the user drags toward a desktop that does
            // not exist (no left desktop for p < 0, no right desktop for p > 0),
            // strongly resist so the curtain barely moves and no fake neighbour is
            // ever revealed. The resisted magnitude stays well under CommitDistance
            // so FinishClose never commits a switch into a non-existent edge.
            // Same-thread accessor for EndDrag's commit decision (both run on the
            // STA UI thread, the same thread that sets the edge-availability flags
            // during InitializeAndShow), so no cross-thread synchronization is needed.
            internal double ApplyEdgeResistanceFor(double p)
            {
                return ApplyEdgeResistance(p);
            }

            private double ApplyEdgeResistance(double p)
            {
                if (double.IsNaN(p) || double.IsInfinity(p)) return 0.0;
                if (p > 0.0 && !_hasRightDesktop)
                {
                    return 0.22 * (1.0 - Math.Exp(-p * 3.0));
                }
                if (p < 0.0 && !_hasLeftDesktop)
                {
                    return -0.22 * (1.0 - Math.Exp(-(-p) * 3.0));
                }
                return p;
            }

            public void SetDriveTarget(double p)
            {
                lock (_driveLock)
                {
                    if (_settling) return;
                    _driven = true;
                    _target = ApplyEdgeResistance(p);
                    WakeAnimLocked();
                }
            }

            public void Settle(int commitDir, double releaseVelocity)
            {
                if (_closing) return;
                // Never commit a switch toward a non-existent edge desktop.
                if ((commitDir < 0 && !_hasLeftDesktop) || (commitDir > 0 && !_hasRightDesktop))
                {
                    commitDir = 0;
                    releaseVelocity = 0.0;
                }
                lock (_driveLock)
                {
                    _driven = false;
                    _settling = true;
                    _commitDir = commitDir;
                    _goal = (double)commitDir;
                    _velocity = releaseVelocity;
                    _settleSeq++;
                    WakeAnimLocked();
                }
            }

            // ---- Animation thread ----

            private void AnimLoop()
            {
                Stopwatch watch = Stopwatch.StartNew();
                long lastTicks = watch.ElapsedTicks;
                double freq = Stopwatch.Frequency;

                try
                {
                    while (!_stopAnim && !_closing)
                    {
                        bool shouldSleep = false;
                        bool isDriven = false;
                        double driveTarget = 0.0;
                        double settleGoal = 0.0;
                        int frameSettleSeq = 0;

                        lock (_driveLock)
                        {
                            long latestSeq = Interlocked.Read(ref _owner._driveSeq);
                            bool hasFreshDrive = (latestSeq != _lastAnimDriveSeq);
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
                                if (hasFreshDrive)
                                {
                                    _lastAnimDriveSeq = latestSeq;
                                    if (!_settling)
                                    {
                                        _target = ApplyEdgeResistance(
                                            BitConverter.Int64BitsToDouble(Interlocked.Read(ref _owner._pendingDriveBits)));
                                        _driven = true;
                                    }
                                }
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

                        long now = watch.ElapsedTicks;
                        double rawDt = (now - lastTicks) / freq;
                        lastTicks = now;
                        if (rawDt < 0.001) rawDt = 1.0 / 60.0;
                        if (rawDt > 0.05) rawDt = 0.05;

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
                            else
                            {
                                double alpha = 1.0 - Math.Exp(-110.0 * rawDt);
                                double step = diff * alpha;
                                _velocity = _velocity * 0.55 + (step / rawDt) * 0.45;
                                _prog += step;
                            }
                        }
                        else
                        {
                            Spring1D spring = new Spring1D(_prog, _velocity);
                            spring.Step(settleGoal, SpringOmega, SpringZeta, rawDt);
                            _velocity = spring.Velocity;
                            _prog = spring.Value;
                            if (_prog < -MaxAbsDrive) _prog = -MaxAbsDrive;
                            if (_prog > MaxAbsDrive) _prog = MaxAbsDrive;

                            if (spring.IsSettled(settleGoal))
                            {
                                _prog = settleGoal;
                                _velocity = 0.0;
                                reachedRest = true;
                            }
                        }

                        RenderAtProgress(_prog);

                        if (_settling && reachedRest)
                        {
                            int dir;
                            lock (_driveLock)
                            {
                                dir = _commitDir;
                            }
                            _owner.PostToUi(delegate { FinishClose(dir); });
                            return;
                        }

                        if (reachedRest && !_settling)
                        {
                            lock (_driveLock)
                            {
                                if (_settleSeq == frameSettleSeq
                                    && Interlocked.Read(ref _owner._driveSeq) == _lastAnimDriveSeq)
                                {
                                    _animActive = false;
                                }
                            }
                        }

                        if (DesktopSwitchNative.DwmFlush() != 0)
                        {
                            Thread.Sleep(4);
                        }
                    }
                }
                catch (Exception ex)
                {
                    _owner.Log("DesktopSwitchOverlay: anim thread error: " + ex.Message);
                }
            }

            // ---- Commit & teardown (runs on the STA UI thread) ----

            private void FinishClose(int commitDir)
            {
                if (_closing) return;
                _closing = true;
                _stopAnim = true;
                try { _animWake.Set(); }
                catch (ObjectDisposedException) { }

                Thread at;
                lock (_driveLock)
                {
                    at = _animThread;
                    _animThread = null;
                }
                if (at != null && at != Thread.CurrentThread)
                {
                    at.Join(300);
                }

                try
                {
                    if (commitDir != 0)
                    {
                        RenderAtProgress((double)commitDir);
                        DesktopSwitchNative.SetLayeredWindowAttributes(
                            _hostHwnd, 0, 255, DesktopSwitchNative.LWA_ALPHA);

                        try { DesktopSwitchNative.SendSwitchDesktop(commitDir > 0); }
                        catch (Exception) { }

                        // Confirm the switch actually happened before advancing the slot.
                        // Poll the virtual-desktop registry state underneath the opaque
                        // curtain; only commit the slot counter once the current GUID
                        // changed. Fall back to a fixed sleep when GUID tracking is off.
                        bool switched = false;
                        if (_guidKnown && _startDesktopGuid != Guid.Empty)
                        {
                            int waited = 0;
                            while (waited < 320)
                            {
                                Thread.Sleep(15);
                                waited += 15;
                                Guid nowId;
                                Guid[] nowAll;
                                if (ReadVirtualDesktopState(out nowId, out nowAll)
                                    && nowId != Guid.Empty
                                    && nowId != _startDesktopGuid)
                                {
                                    switched = true;
                                    break;
                                }
                            }
                        }
                        else
                        {
                            Thread.Sleep(CommitWaitMs);
                            switched = true;
                        }

                        if (switched)
                        {
                            _slot += commitDir;
                            _owner._currentSlot = _slot;
                        }

                        byte[] steps = new byte[] { 160, 64, 0 };
                        for (int i = 0; i < steps.Length; i++)
                        {
                            DesktopSwitchNative.SetLayeredWindowAttributes(
                                _hostHwnd, 0, steps[i], DesktopSwitchNative.LWA_ALPHA);
                            DesktopSwitchNative.DwmFlush();
                        }
                    }
                    else
                    {
                        RenderAtProgress(0.0);
                        DesktopSwitchNative.DwmFlush();
                        byte[] steps = new byte[] { 128, 0 };
                        for (int i = 0; i < steps.Length; i++)
                        {
                            DesktopSwitchNative.SetLayeredWindowAttributes(
                                _hostHwnd, 0, steps[i], DesktopSwitchNative.LWA_ALPHA);
                            DesktopSwitchNative.DwmFlush();
                        }
                    }
                }
                catch (Exception ex)
                {
                    _owner.Log("DesktopSwitchOverlay: FinishClose error: " + ex.Message);
                }

                TeardownVisuals();
                _owner.OnSessionClosed(this);
            }

            public void ForceCloseImmediate()
            {
                _closing = true;
                _stopAnim = true;
                try { _animWake.Set(); }
                catch (ObjectDisposedException) { }
                Thread at;
                lock (_driveLock)
                {
                    at = _animThread;
                    _animThread = null;
                }
                if (at != null && at.IsAlive && Thread.CurrentThread != at)
                {
                    at.Join(300);
                }
                TeardownVisuals();
            }

            private void TeardownVisuals()
            {
                if (_hostForm != null)
                {
                    try { _hostForm.Close(); } catch { }
                    try { _hostForm.Dispose(); } catch { }
                    _hostForm = null;
                }
                _hostHwnd = IntPtr.Zero;

                FreeDc(ref _curDc, ref _curBmp, ref _curOldBmp);
                FreeDc(ref _leftDc, ref _leftBmp, ref _leftOldBmp);
                FreeDc(ref _rightDc, ref _rightBmp, ref _rightOldBmp);
                FreeDc(ref _backDc, ref _backBmp, ref _backOldBmp);

                try { _animWake.Dispose(); }
                catch (ObjectDisposedException) { }
            }

            private static void FreeDc(ref IntPtr dc, ref IntPtr bmp, ref IntPtr oldBmp)
            {
                if (dc != IntPtr.Zero)
                {
                    if (oldBmp != IntPtr.Zero)
                    {
                        DesktopSwitchNative.SelectObject(dc, oldBmp);
                        oldBmp = IntPtr.Zero;
                    }
                    DesktopSwitchNative.DeleteDC(dc);
                    dc = IntPtr.Zero;
                }
                if (bmp != IntPtr.Zero)
                {
                    DesktopSwitchNative.DeleteObject(bmp);
                    bmp = IntPtr.Zero;
                }
            }
        }

        // ---- Borderless, topmost, non-activating layered host form ----

        private sealed class HostForm : Form
        {
            public HostForm(string appTitle)
            {
                Text = appTitle + " Desktop Switch";
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                TopMost = true;
                SetStyle(ControlStyles.Opaque, true);
                SetStyle(ControlStyles.AllPaintingInWmPaint, true);
            }

            protected override bool ShowWithoutActivation
            {
                get { return true; }
            }

            protected override CreateParams CreateParams
            {
                get
                {
                    CreateParams cp = base.CreateParams;
                    cp.ExStyle |= DesktopSwitchNative.WS_EX_TOPMOST
                        | DesktopSwitchNative.WS_EX_TOOLWINDOW
                        | DesktopSwitchNative.WS_EX_NOACTIVATE
                        | DesktopSwitchNative.WS_EX_LAYERED;
                    return cp;
                }
            }

            protected override void OnPaintBackground(PaintEventArgs e)
            {
                // Painted directly via BitBlt; suppress default background erase.
            }
        }

        // ---- Private P/Invokes (no coupling with ExposeOverlay internals) ----

        private static class DesktopSwitchNative
        {
            public const int WS_EX_TOOLWINDOW = 0x00000080;
            public const int WS_EX_LAYERED = 0x00080000;
            public const int WS_EX_NOACTIVATE = 0x08000000;
            public const int WS_EX_TOPMOST = 0x00000008;

            public const uint LWA_ALPHA = 2;
            public const int SW_SHOWNOACTIVATE = 4;

            public const uint SWP_NOACTIVATE = 0x0010;
            public const uint SWP_SHOWWINDOW = 0x0040;
            public static readonly IntPtr HWND_TOPMOST = new IntPtr(-1);

            public const uint MONITOR_DEFAULTTONEAREST = 2;
            public const int MDT_EFFECTIVE_DPI = 0;

            public const int DWMWA_WINDOW_CORNER_PREFERENCE = 33;
            public const int DWMWCP_DONOTROUND = 1;

            public const int SRCCOPY = 0x00CC0020;
            public const int CAPTUREBLT = 0x40000000;

            [StructLayout(LayoutKind.Sequential)]
            public struct POINT
            {
                public int x;
                public int y;
            }

            // ---- SendInput keyboard chord (self-contained, matches WinMouseFix /
            // MacTrackpadFix layout: x64 INPUT = 40 bytes, KEYBDINPUT = 24 bytes). ----

            private const ushort VK_CONTROL = 0x11;
            private const ushort VK_LEFT = 0x25;
            private const ushort VK_RIGHT = 0x27;
            private const ushort VK_LWIN = 0x5B;

            private const uint INPUT_KEYBOARD = 1;
            private const uint KEYEVENTF_EXTENDEDKEY = 0x0001;
            private const uint KEYEVENTF_KEYUP = 0x0002;

            private static readonly object SendLock = new object();

#pragma warning disable 0649
            [StructLayout(LayoutKind.Sequential)]
            private struct MOUSEINPUT
            {
                public int dx;
                public int dy;
                public uint mouseData;
                public uint dwFlags;
                public uint time;
                public UIntPtr dwExtraInfo;
            }

            [StructLayout(LayoutKind.Sequential)]
            private struct KEYBDINPUT
            {
                public ushort wVk;
                public ushort wScan;
                public uint dwFlags;
                public uint time;
                public UIntPtr dwExtraInfo;
            }

            [StructLayout(LayoutKind.Sequential)]
            private struct HARDWAREINPUT
            {
                public uint uMsg;
                public ushort wParamL;
                public ushort wParamH;
            }

            [StructLayout(LayoutKind.Explicit)]
            private struct INPUTUNION
            {
                [FieldOffset(0)]
                public MOUSEINPUT mi;
                [FieldOffset(0)]
                public KEYBDINPUT ki;
                [FieldOffset(0)]
                public HARDWAREINPUT hi;
            }

            [StructLayout(LayoutKind.Sequential)]
            private struct INPUT
            {
                public uint type;
                public INPUTUNION u;
            }
#pragma warning restore 0649

            [DllImport("user32.dll", SetLastError = true)]
            private static extern uint SendInput(uint nInputs, INPUT[] pInputs, int cbSize);

            public static void SendSwitchDesktop(bool toRight)
            {
                ushort arrow = toRight ? VK_RIGHT : VK_LEFT;
                ushort[] keys = new ushort[] { VK_LWIN, VK_CONTROL, arrow };
                int n = keys.Length;
                int cbSize = Marshal.SizeOf(typeof(INPUT));
                INPUT[] inputs = new INPUT[n * 2];
                for (int i = 0; i < n; i++)
                {
                    inputs[i] = MakeKeyInput(keys[i], false);
                }
                for (int i = 0; i < n; i++)
                {
                    inputs[n + i] = MakeKeyInput(keys[n - 1 - i], true);
                }

                lock (SendLock)
                {
                    bool allSent = false;
                    try
                    {
                        uint sent = SendInput((uint)inputs.Length, inputs, cbSize);
                        allSent = (sent == (uint)inputs.Length);
                    }
                    finally
                    {
                        if (!allSent)
                        {
                            try
                            {
                                INPUT[] releaseOnly = new INPUT[n];
                                for (int i = 0; i < n; i++)
                                {
                                    releaseOnly[i] = MakeKeyInput(keys[n - 1 - i], true);
                                }
                                SendInput((uint)releaseOnly.Length, releaseOnly, cbSize);
                            }
                            catch (Exception)
                            {
                            }
                        }
                    }
                }
            }

            private static INPUT MakeKeyInput(ushort vk, bool keyUp)
            {
                INPUT inp = new INPUT();
                inp.type = INPUT_KEYBOARD;
                inp.u.ki.wVk = vk;
                inp.u.ki.wScan = 0;
                inp.u.ki.dwFlags = keyUp ? KEYEVENTF_KEYUP : 0;
                if (vk == VK_LEFT || vk == VK_RIGHT || vk == VK_LWIN)
                {
                    inp.u.ki.dwFlags |= KEYEVENTF_EXTENDEDKEY;
                }
                inp.u.ki.time = 0;
                inp.u.ki.dwExtraInfo = UIntPtr.Zero;
                return inp;
            }

            [DllImport("user32.dll")]
            public static extern IntPtr GetDC(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern int ReleaseDC(IntPtr hWnd, IntPtr hDC);

            [DllImport("user32.dll")]
            public static extern bool SetLayeredWindowAttributes(IntPtr hwnd, uint crKey, byte bAlpha, uint dwFlags);

            [DllImport("user32.dll")]
            public static extern bool ShowWindow(IntPtr hWnd, int nCmdShow);

            [DllImport("user32.dll")]
            public static extern bool SetWindowPos(IntPtr hWnd, IntPtr hWndInsertAfter, int X, int Y, int cx, int cy, uint uFlags);

            [DllImport("user32.dll")]
            public static extern bool BringWindowToTop(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern IntPtr MonitorFromPoint(POINT pt, uint dwFlags);

            [DllImport("dwmapi.dll")]
            public static extern int DwmFlush();

            [DllImport("dwmapi.dll", EntryPoint = "DwmSetWindowAttribute")]
            public static extern int DwmSetWindowAttributeInt(IntPtr hwnd, int attr, ref int value, int size);

            [DllImport("shcore.dll")]
            public static extern int GetDpiForMonitor(IntPtr hmonitor, int dpiType, out uint dpiX, out uint dpiY);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateCompatibleDC(IntPtr hdc);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateCompatibleBitmap(IntPtr hdc, int cx, int cy);

            [DllImport("gdi32.dll")]
            public static extern IntPtr SelectObject(IntPtr hdc, IntPtr h);

            [DllImport("gdi32.dll")]
            public static extern bool DeleteDC(IntPtr hdc);

            [DllImport("gdi32.dll")]
            public static extern bool DeleteObject(IntPtr ho);

            [DllImport("gdi32.dll")]
            public static extern bool BitBlt(IntPtr hdcDest, int xDest, int yDest, int wDest, int hDest,
                IntPtr hdcSrc, int xSrc, int ySrc, int rop);
        }
    }
}
