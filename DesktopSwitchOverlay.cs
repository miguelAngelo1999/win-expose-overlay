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

        // Part 2: owner-level resampler so Drive() can record samples even before
        // _isOpen flips true (the Session borrows this exact instance on open, keeping
        // any samples pushed during the ~150 ms open dispatch window). Reset only at a
        // genuine new-drag session start in BeginInternal.
        private readonly DriveResampler _resampler = new DriveResampler();
        private long _closedResamplerHead;

        private volatile Session _session;

        // LRU snapshot cache keyed by desktop key string (GUID hex when the virtual
        // desktop registry state is readable, else the fallback slot integer as text),
        // so snapshots never drift onto the wrong desktop. Owned on the STA thread.
        private readonly Dictionary<string, SlotSnapshot> _slotSnapshots = new Dictionary<string, SlotSnapshot>();
        private int _currentSlot;
        private int _cacheMonW;
        private int _cacheMonH;

        // ---- UI-thread-owned reusable GDI pool + prewarmed real wallpaper ----
        // Created, resized, and used ONLY on the STA UI thread; freed ONLY in
        // Dispose() (on the UI thread, after any active Session is closed). The
        // active Session borrows these via the pool accessors and never frees them.
        private int _poolW;
        private int _poolH;
        private IntPtr _poolCurDc;
        private IntPtr _poolCurBmp;
        private IntPtr _poolCurOld;
        private IntPtr _poolBackDc;
        private IntPtr _poolBackBmp;
        private IntPtr _poolBackOld;

        // Prewarmed real Windows desktop wallpaper, cover-fit once onto _wallDc at
        // (_poolW x _poolH). Reloaded only when the wallpaper path/mtime or the
        // monitor size changes; the cheap path check keeps open well under 0.5 ms.
        private int _wallW;
        private int _wallH;
        private IntPtr _wallDc;
        private IntPtr _wallBmp;
        private IntPtr _wallOld;
        private string _wallPath;
        private DateTime _wallMtimeUtc;

        // Lazily painted single dark placeholder DC, used ONLY when the real
        // wallpaper failed to load, so unvisited neighbours never flash black.
        private IntPtr _fallbackDc;
        private IntPtr _fallbackBmp;
        private IntPtr _fallbackOld;
        private int _fallbackW;
        private int _fallbackH;

        // Cached gap-strip brush, COLORREF 0x00BBGGRR = RGB(11, 11, 15).
        private IntPtr _gapBrush;

        // P0-3: cached live-wallpaper window handle (the WorkerW that hosts the
        // wallpaper behind the desktop icons, else Progman). Resolved once in
        // PrewarmOnUiThread via the Progman 0x052C spawn-WorkerW message and reused by
        // each Session's RegisterDwmThumbnails. Re-resolved when it is no longer a valid
        // window. UI thread only.
        private IntPtr _cachedWallpaperHwnd;

        // Per-open phase timings (ms) reported back from Session.InitializeAndShow,
        // written on the STA UI thread and read on the same thread for the log line.
        private double _lastCapSnapMs;
        private double _lastCapMs;
        private double _lastRegMs;
        private double _lastShowMs;
        // Part 4: window count registered on the last open (DWM path), for the open line.
        private int _lastWins;
        private bool _lastLeftSnap;
        private bool _lastRightSnap;
        private bool _lastTbSlide;
        private bool _lastTbLeft;
        private bool _lastTbRight;

        // Post-switch background snapshot timer (UI thread only). Fires 350 ms after
        // FinishClose hides the overlay so the newly arrived desktop is cached at 0 ms
        // open latency for the next swipe.
        private System.Windows.Forms.Timer _postSwitchSnapTimer;
        private Rectangle _postSwitchMonBounds;
        private Rectangle _postSwitchWorkBounds;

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
                    // Align the slot counter to the real desktop index whenever the GUID
                    // state is known, so edge gating and slide direction follow Windows.
                    _currentSlot = idx;
                    Log(string.Format(
                        "DesktopSwitchOverlay: resolve idx={0} count={1} hasL={2} hasR={3} guidKnown={4} slot={5}",
                        idx, all.Length, hasLeft, hasRight, guidKnown, slot));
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

            // Fire a one-shot warmup off the constructor so DWM / GDI+ DLLs and their
            // JIT paths are hot before the first swipe, without blocking construction
            // and without opening any window.
            Thread warm = new Thread(PrewarmWorker);
            warm.IsBackground = true;
            warm.Name = _appTitle + "DesktopSwitchPrewarm";
            warm.Start();
        }

        private void PrewarmWorker()
        {
            try
            {
                if (_disposed) return;
                if (EnsureUiReady(2000))
                {
                    // Prewarm marshals itself onto the UI thread, so call it directly.
                    Prewarm();
                }
            }
            catch
            {
            }
        }

        public bool IsOpen
        {
            get { return _isOpen && !_disposed; }
        }

        // Coalescing flag for a queued cross-thread prewarm dispatch; cleared in the
        // finally on the UI thread so wake-from-idle calls actually re-warm the
        // wallpaper / pool pages instead of latching permanently.
        private int _prewarmQueued;
        // One-shot flag for the initial 16x16 GDI+ / DWM JIT touch only.
        private int _gdiJitWarmed;

        // Lightly touch DWM composition and GDI+ so their DLLs load and the relevant
        // JIT paths warm before the first desktop swipe, and (re)allocate the reusable
        // GDI pool and wallpaper on the STA UI thread. Safe no-op when disposed or when
        // a drag session is already active, and never opens a window or triggers any
        // desktop switch. Callable at startup and on wake; idempotent per dispatch.
        public void Prewarm()
        {
            if (_disposed || _isOpen)
            {
                return;
            }
            if (Thread.CurrentThread != _uiThread)
            {
                if (Interlocked.CompareExchange(ref _prewarmQueued, 1, 0) != 0)
                {
                    return;
                }
                bool posted = false;
                try
                {
                    Control inv = _invoker;
                    if (inv != null && !_disposed)
                    {
                        try
                        {
                            inv.BeginInvoke(new Action(delegate
                            {
                                try { PrewarmOnUiThread(); }
                                finally { Interlocked.Exchange(ref _prewarmQueued, 0); }
                            }));
                            posted = true;
                        }
                        catch
                        {
                        }
                    }
                }
                finally
                {
                    if (!posted)
                    {
                        Interlocked.Exchange(ref _prewarmQueued, 0);
                    }
                }
                return;
            }
            PrewarmOnUiThread();
        }

        // UI-thread body of Prewarm. All GDI pool / wallpaper work runs here so it never
        // races the STA thread. The JIT touch runs once; pool / wallpaper re-warm each
        // call so wake-from-idle restores freed pages.
        private void PrewarmOnUiThread()
        {
            if (_disposed || _isOpen)
            {
                return;
            }
            if (Interlocked.CompareExchange(ref _gdiJitWarmed, 1, 0) == 0)
            {
                try
                {
                    bool composition;
                    DesktopSwitchNative.DwmIsCompositionEnabled(out composition);
                }
                catch
                {
                }
                try
                {
                    using (Bitmap bmp = new Bitmap(16, 16))
                    using (Graphics g = Graphics.FromImage(bmp))
                    {
                        using (SolidBrush brush = new SolidBrush(Color.FromArgb(0x0B, 0x0B, 0x0F)))
                        {
                            g.FillRectangle(brush, 0, 0, 16, 16);
                        }
                    }
                }
                catch
                {
                }
            }

            // Pre-allocate the reusable GDI pool and load the real wallpaper on the
            // STA UI thread so the first swipe allocates zero large bitmaps and shows
            // a crisp wallpaper for unvisited neighbours. Best-effort: any failure
            // leaves the pool empty and the session falls back to per-open allocation.
            try
            {
                Screen primaryScreen = Screen.PrimaryScreen;
                Rectangle primary = primaryScreen.Bounds;
                Rectangle primaryWork = primaryScreen.WorkingArea;
                int monW = Math.Max(1, primary.Width);
                int monH = Math.Max(1, primary.Height);
                EnsurePool(monW, monH);
                EnsureWallpaper(monW, monH);
                EnsureGapBrush();
                ResolveWallpaperHwnd();

                if (!_disposed && !_isOpen && primaryWork.Width >= 1 && primaryWork.Height >= 1)
                {
                    if (_cacheMonW != monW || _cacheMonH != monH)
                    {
                        DisposeSlotCache();
                        _cacheMonW = monW;
                        _cacheMonH = monH;
                    }
                    string curKey;
                    string leftKey;
                    string rightKey;
                    bool hasLeft;
                    bool hasRight;
                    bool guidKnown;
                    Guid curId;
                    ResolveDesktopKeyAndEdges(
                        _currentSlot, out curKey, out leftKey, out rightKey,
                        out hasLeft, out hasRight, out guidKnown, out curId);
                    CaptureMonitorSnapshotToCache(curKey, primary, primaryWork);
                }
            }
            catch
            {
            }
        }

        // Create or resize the reusable current/back pool DCs to (w, h). UI thread only.
        private void EnsurePool(int w, int h)
        {
            if (w < 1) w = 1;
            if (h < 1) h = 1;
            if (_poolCurDc != IntPtr.Zero && _poolBackDc != IntPtr.Zero && _poolW == w && _poolH == h)
            {
                return;
            }
            FreePool();
            IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
            if (screenDc == IntPtr.Zero) return;
            try
            {
                _poolCurDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                _poolCurBmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, w, h);
                _poolBackDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                _poolBackBmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, w, h);
                if (_poolCurDc == IntPtr.Zero || _poolCurBmp == IntPtr.Zero
                    || _poolBackDc == IntPtr.Zero || _poolBackBmp == IntPtr.Zero)
                {
                    FreePool();
                    return;
                }
                _poolCurOld = DesktopSwitchNative.SelectObject(_poolCurDc, _poolCurBmp);
                _poolBackOld = DesktopSwitchNative.SelectObject(_poolBackDc, _poolBackBmp);
                _poolW = w;
                _poolH = h;
            }
            finally
            {
                DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
            }
        }

        private void FreePool()
        {
            FreeOwnerDc(ref _poolCurDc, ref _poolCurBmp, ref _poolCurOld);
            FreeOwnerDc(ref _poolBackDc, ref _poolBackBmp, ref _poolBackOld);
            _poolW = 0;
            _poolH = 0;
        }

        // Resolve the active wallpaper path from SPI_GETDESKWALLPAPER, falling back
        // to %APPDATA%\Microsoft\Windows\Themes\TranscodedWallpaper.
        private static string ResolveWallpaperPath()
        {
            try
            {
                System.Text.StringBuilder sb = new System.Text.StringBuilder(520);
                if (DesktopSwitchNative.SystemParametersInfo(
                        DesktopSwitchNative.SPI_GETDESKWALLPAPER, (uint)sb.Capacity, sb, 0))
                {
                    string p = sb.ToString();
                    if (!string.IsNullOrEmpty(p) && System.IO.File.Exists(p))
                    {
                        return p;
                    }
                }
            }
            catch
            {
            }
            try
            {
                string appData = Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData);
                if (!string.IsNullOrEmpty(appData))
                {
                    string transcoded = System.IO.Path.Combine(
                        appData, "Microsoft\\Windows\\Themes\\TranscodedWallpaper");
                    if (System.IO.File.Exists(transcoded))
                    {
                        return transcoded;
                    }
                }
            }
            catch
            {
            }
            return null;
        }

        // Load and cover-fit the real wallpaper onto _wallDc at (w, h). Skips the
        // expensive reload when the resolved path, its mtime, and the size are all
        // unchanged, so a prewarmed open stays well under 0.5 ms. UI thread only.
        private void EnsureWallpaper(int w, int h)
        {
            if (w < 1) w = 1;
            if (h < 1) h = 1;
            string path = ResolveWallpaperPath();
            DateTime mtime = DateTime.MinValue;
            if (!string.IsNullOrEmpty(path))
            {
                try { mtime = System.IO.File.GetLastWriteTimeUtc(path); }
                catch { mtime = DateTime.MinValue; }
            }

            bool samePath = string.Equals(path, _wallPath, StringComparison.OrdinalIgnoreCase);
            if (_wallDc != IntPtr.Zero && _wallW == w && _wallH == h
                && samePath && mtime == _wallMtimeUtc)
            {
                return;
            }

            FreeOwnerDc(ref _wallDc, ref _wallBmp, ref _wallOld);
            _wallW = 0;
            _wallH = 0;
            _wallPath = path;
            _wallMtimeUtc = mtime;
            if (string.IsNullOrEmpty(path)) return;

            IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
            if (screenDc == IntPtr.Zero) return;
            IntPtr dc = IntPtr.Zero;
            IntPtr bmp = IntPtr.Zero;
            IntPtr old = IntPtr.Zero;
            bool kept = false;
            try
            {
                dc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                bmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, w, h);
                if (dc == IntPtr.Zero || bmp == IntPtr.Zero) return;
                old = DesktopSwitchNative.SelectObject(dc, bmp);
                using (Graphics g = Graphics.FromHdc(dc))
                {
                    using (SolidBrush bg = new SolidBrush(Color.FromArgb(0x0B, 0x0B, 0x0F)))
                    {
                        g.FillRectangle(bg, 0, 0, w, h);
                    }
                    g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                    using (Image src = Image.FromFile(path))
                    {
                        float cover = Math.Max(w / (float)src.Width, h / (float)src.Height);
                        float dw = src.Width * cover;
                        float dh = src.Height * cover;
                        g.DrawImage(src, (w - dw) * 0.5f, (h - dh) * 0.5f, dw, dh);
                    }
                }
                _wallDc = dc;
                _wallBmp = bmp;
                _wallOld = old;
                _wallW = w;
                _wallH = h;
                kept = true;
            }
            catch
            {
            }
            finally
            {
                if (!kept)
                {
                    if (old != IntPtr.Zero && dc != IntPtr.Zero)
                    {
                        DesktopSwitchNative.SelectObject(dc, old);
                    }
                    if (dc != IntPtr.Zero) DesktopSwitchNative.DeleteDC(dc);
                    if (bmp != IntPtr.Zero) DesktopSwitchNative.DeleteObject(bmp);
                }
                DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
            }
        }

        private void EnsureGapBrush()
        {
            if (_gapBrush == IntPtr.Zero)
            {
                _gapBrush = DesktopSwitchNative.CreateSolidBrush(0x000F0B0B);
            }
        }

        // P0-3: resolve the live desktop wallpaper window exactly like
        // ExposeOverlay.GetDesktopWindowHandle. Send Progman the undocumented 0x052C
        // message so Explorer spawns the WorkerW that holds the wallpaper behind the
        // icons, then EnumWindows for the top-level window that owns a SHELLDLL_DefView
        // child and take its sibling WorkerW; fall back to Progman. Cached and reused
        // across opens; re-resolved when the cached handle is no longer a window.
        internal IntPtr ResolveWallpaperHwnd()
        {
            if (_cachedWallpaperHwnd != IntPtr.Zero
                && DesktopSwitchNative.IsWindow(_cachedWallpaperHwnd))
            {
                return _cachedWallpaperHwnd;
            }

            IntPtr progman = DesktopSwitchNative.FindWindow("Progman", null);
            if (progman == IntPtr.Zero)
            {
                _cachedWallpaperHwnd = IntPtr.Zero;
                return IntPtr.Zero;
            }

            IntPtr ignored;
            DesktopSwitchNative.SendMessageTimeout(
                progman, 0x052C, IntPtr.Zero, IntPtr.Zero, 0, 250, out ignored);

            IntPtr workerW = IntPtr.Zero;
            DesktopSwitchNative.EnumWindows(delegate(IntPtr hwnd, IntPtr lParam)
            {
                if (DesktopSwitchNative.FindWindowEx(hwnd, IntPtr.Zero, "SHELLDLL_DefView", null) != IntPtr.Zero)
                {
                    workerW = DesktopSwitchNative.FindWindowEx(IntPtr.Zero, hwnd, "WorkerW", null);
                    return false;
                }
                return true;
            }, IntPtr.Zero);

            _cachedWallpaperHwnd = workerW != IntPtr.Zero ? workerW : progman;
            return _cachedWallpaperHwnd;
        }

        // Returns a borrowed source DC for an unvisited neighbour at (w, h): the real
        // wallpaper DC in O(1) when it loaded, otherwise a single lazily painted dark
        // placeholder DC. The caller MUST NOT free the returned DC; the owner frees
        // both in Dispose(). UI thread only.
        internal IntPtr GetWallpaperOrFallbackDc(IntPtr screenDc, int w, int h)
        {
            if (_wallDc != IntPtr.Zero && _wallW == w && _wallH == h)
            {
                return _wallDc;
            }
            if (_fallbackDc != IntPtr.Zero && _fallbackW == w && _fallbackH == h)
            {
                return _fallbackDc;
            }
            FreeOwnerDc(ref _fallbackDc, ref _fallbackBmp, ref _fallbackOld);
            _fallbackW = 0;
            _fallbackH = 0;
            IntPtr dc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
            IntPtr bmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, w, h);
            if (dc == IntPtr.Zero || bmp == IntPtr.Zero)
            {
                if (dc != IntPtr.Zero) DesktopSwitchNative.DeleteDC(dc);
                if (bmp != IntPtr.Zero) DesktopSwitchNative.DeleteObject(bmp);
                return IntPtr.Zero;
            }
            IntPtr old = DesktopSwitchNative.SelectObject(dc, bmp);
            try
            {
                using (Graphics g = Graphics.FromHdc(dc))
                {
                    using (LinearGradientBrush grad = new LinearGradientBrush(
                        new Rectangle(0, 0, w, h),
                        Color.FromArgb(22, 22, 30),
                        Color.FromArgb(10, 10, 15),
                        LinearGradientMode.Vertical))
                    {
                        g.FillRectangle(grad, 0, 0, w, h);
                    }
                    g.SmoothingMode = SmoothingMode.AntiAlias;
                    g.TextRenderingHint = System.Drawing.Text.TextRenderingHint.ClearTypeGridFit;
                    string label = "Desktop";
                    using (Font font = new Font("Segoe UI", 34.0f, FontStyle.Regular, GraphicsUnit.Pixel))
                    using (SolidBrush text = new SolidBrush(Color.FromArgb(210, 235, 235, 240)))
                    {
                        SizeF sz = g.MeasureString(label, font);
                        float x = (w - sz.Width) * 0.5f;
                        float y = (h - sz.Height) * 0.5f;
                        g.DrawString(label, font, text, x, y);
                    }
                }
            }
            catch
            {
            }
            _fallbackDc = dc;
            _fallbackBmp = bmp;
            _fallbackOld = old;
            _fallbackW = w;
            _fallbackH = h;
            return _fallbackDc;
        }

        // Borrow accessors so the active Session reuses the pooled DCs. UI thread only.
        internal bool TryGetPool(int w, int h, out IntPtr curDc, out IntPtr backDc)
        {
            EnsurePool(w, h);
            EnsureWallpaper(w, h);
            EnsureGapBrush();
            curDc = _poolCurDc;
            backDc = _poolBackDc;
            return _poolCurDc != IntPtr.Zero && _poolBackDc != IntPtr.Zero;
        }

        internal IntPtr GapBrush
        {
            get { return _gapBrush; }
        }

        private static void FreeOwnerDc(ref IntPtr dc, ref IntPtr bmp, ref IntPtr oldBmp)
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

        private void FreePooledResources()
        {
            FreePool();
            FreeOwnerDc(ref _wallDc, ref _wallBmp, ref _wallOld);
            _wallW = 0;
            _wallH = 0;
            _wallPath = null;
            FreeOwnerDc(ref _fallbackDc, ref _fallbackBmp, ref _fallbackOld);
            _fallbackW = 0;
            _fallbackH = 0;
            if (_gapBrush != IntPtr.Zero)
            {
                DesktopSwitchNative.DeleteObject(_gapBrush);
                _gapBrush = IntPtr.Zero;
            }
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

        // Instant discrete desktop switch for click / scroll chords (no drag overlay).
        // Tries the Windows 11 24H2/25H2 COM IVirtualDesktopManagerInternal path first
        // (a few ms, no synthetic key chord), and only falls back to the Win+Ctrl+Arrow
        // SendInput chord when COM is unsupported or errors on this Windows build.
        // Returns true when the switch was issued (COM switched, or SendInput sent the
        // full chord); an already-at-edge COM result returns true without switching.
        public static bool SwitchDesktopDirect(bool toRight, Action<string> log)
        {
            bool comHandled;
            bool comSwitched;
            bool atEdge;
            string comDiag;
            bool comResult = DesktopSwitchNative.TrySwitchDesktopCom(
                toRight, out comHandled, out comSwitched, out atEdge, out comDiag);

            if (comHandled)
            {
                if (log != null)
                {
                    try
                    {
                        log(string.Format(
                            "DesktopSwitchOverlay: SwitchDesktopDirect mode=COM right={0} switched={1} atEdge={2} diag={3}",
                            toRight, comSwitched, atEdge, comDiag));
                    }
                    catch
                    {
                    }
                }
                return comResult;
            }

            uint sent = 0;
            int err = 0;
            int cbSize = 0;
            bool sendOk = false;
            try
            {
                sendOk = DesktopSwitchNative.SendSwitchDesktop(toRight, out sent, out err, out cbSize);
            }
            catch (Exception ex)
            {
                err = -1;
                if (log != null)
                {
                    try { log("DesktopSwitchOverlay: SwitchDesktopDirect SendInput threw: " + ex.Message); }
                    catch { }
                }
            }

            if (log != null)
            {
                try
                {
                    log(string.Format(
                        "DesktopSwitchOverlay: SwitchDesktopDirect mode=SendInput right={0} switched={1} sent={2}/6 cbSize={3} err={4} comDiag={5}",
                        toRight, sendOk, sent, cbSize, err, comDiag));
                }
                catch
                {
                }
            }
            return sendOk;
        }

        public bool BeginDrag()
        {
            return BeginDrag(0.0);
        }

        public bool BeginDrag(double initialProgress)
        {
            if (_disposed || _isOpen)
            {
                return false;
            }

            // Timestamp before EnsureUiReady / Invoke so the open telemetry measures
            // real cross-thread marshal latency.
            long dispatchTicks = Stopwatch.GetTimestamp();

            // P1-6(2): capture bits then sequence at dispatch so BeginInternal can tell
            // whether a fresh Drive() sample arrived during the open marshal window. When
            // one did, BeginInternal must NOT overwrite _pendingDriveBits (the resampler
            // is a single-writer monotonic ring owned by the input thread during the drag).
            long bitsAtDispatch = Interlocked.Read(ref _pendingDriveBits);
            long seqAtDispatch = Interlocked.Read(ref _driveSeq);

            if (!EnsureUiReady(2000))
            {
                Log("DesktopSwitchOverlay: UI thread not ready for BeginDrag");
                return false;
            }

            bool started = false;
            if (Thread.CurrentThread == _uiThread)
            {
                started = BeginInternal(initialProgress, dispatchTicks, seqAtDispatch, bitsAtDispatch);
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
                        started = BeginInternal(initialProgress, dispatchTicks, seqAtDispatch, bitsAtDispatch);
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
            // Part 2: record into the resampler EVEN BEFORE _isOpen becomes true, so
            // samples pushed during the open dispatch window are available to the very
            // first AnimLoop VBlank sample. Only hard-disposed sessions drop the sample.
            if (_disposed)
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

            _resampler.Push(clamped);

            // P0-2: the resampler records the sample above even before _isOpen flips
            // true (so the first VBlank sample sees pre-open motion), but a pre-open or
            // post-close Drive() must NOT wake a stale/closing _session. Matching
            // ExposeOverlay.Drive(), bail here once the sample is recorded when no live
            // session is open.
            if (!_isOpen)
            {
                Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(clamped));
                Interlocked.Increment(ref _driveSeq);
                return;
            }

            Interlocked.Exchange(ref _pendingDriveBits, BitConverter.DoubleToInt64Bits(clamped));
            Interlocked.Increment(ref _driveSeq);

            Session s = _session;
            if (s != null)
            {
                s.TouchDrive();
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
            _uiThread.Priority = ThreadPriority.Highest;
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
                DisposePostSwitchSnapTimer();
                ForceCleanupSession();
                DisposeSlotCache();
                FreePooledResources();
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
            DisposePostSwitchSnapTimer();
            ForceCleanupSession();
            DisposeSlotCache();
            FreePooledResources();
            if (_appContext != null)
            {
                _appContext.ExitThread();
            }
        }

        // ---- Post-switch background snapshot timer (UI thread only) ----

        private void SchedulePostSwitchSnapshot(Rectangle monBounds, Rectangle workBounds)
        {
            if (_disposed || monBounds.Width < 1 || monBounds.Height < 1)
            {
                return;
            }
            CancelPostSwitchSnapshot();
            _postSwitchMonBounds = monBounds;
            _postSwitchWorkBounds = (workBounds.Width >= 1 && workBounds.Height >= 1) ? workBounds : monBounds;
            if (_postSwitchSnapTimer == null)
            {
                _postSwitchSnapTimer = new System.Windows.Forms.Timer();
                _postSwitchSnapTimer.Interval = 350;
                _postSwitchSnapTimer.Tick += OnPostSwitchSnapTimerTick;
            }
            _postSwitchSnapTimer.Interval = 350;
            _postSwitchSnapTimer.Start();
        }

        private void CancelPostSwitchSnapshot()
        {
            if (_postSwitchSnapTimer != null)
            {
                _postSwitchSnapTimer.Stop();
            }
        }

        private void DisposePostSwitchSnapTimer()
        {
            if (_postSwitchSnapTimer != null)
            {
                try { _postSwitchSnapTimer.Stop(); } catch { }
                try { _postSwitchSnapTimer.Tick -= OnPostSwitchSnapTimerTick; } catch { }
                try { _postSwitchSnapTimer.Dispose(); } catch { }
                _postSwitchSnapTimer = null;
            }
        }

        private void OnPostSwitchSnapTimerTick(object sender, EventArgs e)
        {
            CancelPostSwitchSnapshot();
            if (_disposed || _isOpen)
            {
                return;
            }
            Rectangle monBounds = _postSwitchMonBounds;
            Rectangle workBounds = _postSwitchWorkBounds;
            if (monBounds.Width < 1 || monBounds.Height < 1)
            {
                return;
            }
            try
            {
                string curKey;
                string leftKey;
                string rightKey;
                bool hasLeft;
                bool hasRight;
                bool guidKnown;
                Guid curId;
                ResolveDesktopKeyAndEdges(
                    _currentSlot, out curKey, out leftKey, out rightKey,
                    out hasLeft, out hasRight, out guidKnown, out curId);
                CaptureMonitorSnapshotToCache(curKey, monBounds, workBounds);
            }
            catch
            {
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
                Interlocked.Exchange(ref _closedResamplerHead, _resampler.InputCount);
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
                Interlocked.Exchange(ref _closedResamplerHead, _resampler.InputCount);
            }
        }

        // ---- Session Start ----

        private bool BeginInternal(double initialProgress, long dispatchTicks, long seqAtDispatch, long bitsAtDispatch)
        {
            if (_disposed)
            {
                return false;
            }

            CancelPostSwitchSnapshot();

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
                    Interlocked.Exchange(ref _closedResamplerHead, _resampler.InputCount);
                }
            }

            Session session = null;
            try
            {
                Screen screen = Screen.FromPoint(Cursor.Position);
                Rectangle bounds = screen.Bounds;
                Rectangle workBounds = screen.WorkingArea;
                int monW = Math.Max(1, bounds.Width);
                int monH = Math.Max(1, bounds.Height);

                if (monW != _cacheMonW || monH != _cacheMonH)
                {
                    DisposeSlotCache();
                    _cacheMonW = monW;
                    _cacheMonH = monH;
                }

                double dpiScale = GetDpiScale(bounds);
                // P1-6(2): the resampler is a strictly single-writer monotonic ring that
                // the input thread owns for the whole drag via Drive()->Push(). BeginInternal
                // runs on the UI thread and must NEVER call Reset() or otherwise mutate the
                // ring concurrently with the input pump. Only seed the lock-free
                // _pendingDriveBits snapshot with CompareExchange when neither _driveSeq
                // nor _pendingDriveBits changed since dispatch, so a racing Drive() can
                // never have its fresher sample overwritten by clampedInit.
                double clampedInit = ClampProgressStatic(initialProgress);
                long clampedInitBits = BitConverter.DoubleToInt64Bits(clampedInit);
                if (Interlocked.Read(ref _driveSeq) == seqAtDispatch)
                {
                    Interlocked.CompareExchange(ref _pendingDriveBits, clampedInitBits, bitsAtDispatch);
                }

                double freqMs = Stopwatch.Frequency / 1000.0;
                long openStart = Stopwatch.GetTimestamp();
                double marshalMs = (openStart - dispatchTicks) / freqMs;

                session = new Session(this, bounds, workBounds, dpiScale, _currentSlot);
                if (!session.InitializeAndShow(initialProgress, freqMs))
                {
                    session.ForceCloseImmediate();
                    session = null;
                    return false;
                }

                _session = session;
                session = null;
                _isOpen = true;

                double totalMs = (Stopwatch.GetTimestamp() - dispatchTicks) / freqMs;
                Log(string.Format(
                    "DesktopSwitchOverlay: opened ({0}x{1} @ {2:F0}% DPI, slot={3}, wins={4}, leftSnap={5}, rightSnap={6}, tbSlide={7}, tbL={8}, tbR={9}) in {10:F2}ms timing[marshal={11:F2} cap={12:F2} enum={13:F2} reg={14:F2} show={15:F2}]",
                    monW, monH, dpiScale * 100.0, _currentSlot, _lastWins, _lastLeftSnap, _lastRightSnap, _lastTbSlide, _lastTbLeft, _lastTbRight, totalMs,
                    marshalMs, _lastCapSnapMs, _lastCapMs, _lastRegMs, _lastShowMs));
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

        private static double ClampProgressStatic(double p)
        {
            if (double.IsNaN(p) || double.IsInfinity(p)) return 0.0;
            if (p < -MaxAbsDrive) return -MaxAbsDrive;
            if (p > MaxAbsDrive) return MaxAbsDrive;
            return p;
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

        // ---- Taskbar bounds & 32bpp top-down DIB helpers ----

        private static bool ComputeTaskbarBounds(Rectangle bounds, Rectangle workBounds, out Rectangle tbBounds)
        {
            tbBounds = Rectangle.Empty;
            if (bounds.Width < 1 || bounds.Height < 1 || workBounds.Width < 1 || workBounds.Height < 1)
            {
                return false;
            }
            if (workBounds.Bottom < bounds.Bottom && workBounds.Width == bounds.Width)
            {
                tbBounds = new Rectangle(bounds.Left, workBounds.Bottom, bounds.Width, bounds.Bottom - workBounds.Bottom);
                return tbBounds.Width >= 1 && tbBounds.Height >= 1;
            }
            if (workBounds.Top > bounds.Top && workBounds.Width == bounds.Width)
            {
                tbBounds = new Rectangle(bounds.Left, bounds.Top, bounds.Width, workBounds.Top - bounds.Top);
                return tbBounds.Width >= 1 && tbBounds.Height >= 1;
            }
            return false;
        }

        private static bool CreateDib32TopDown(
            IntPtr screenDc,
            int w,
            int h,
            out IntPtr memDc,
            out IntPtr bmp,
            out IntPtr oldBmp,
            out IntPtr bits)
        {
            memDc = IntPtr.Zero;
            bmp = IntPtr.Zero;
            oldBmp = IntPtr.Zero;
            bits = IntPtr.Zero;
            if (w < 1 || h < 1)
            {
                return false;
            }

            IntPtr dc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
            if (dc == IntPtr.Zero)
            {
                return false;
            }

            DesktopSwitchNative.BITMAPINFO bmi = new DesktopSwitchNative.BITMAPINFO();
            bmi.bmiHeader.biSize = (uint)Marshal.SizeOf(typeof(DesktopSwitchNative.BITMAPINFOHEADER));
            bmi.bmiHeader.biWidth = w;
            bmi.bmiHeader.biHeight = -h;
            bmi.bmiHeader.biPlanes = 1;
            bmi.bmiHeader.biBitCount = 32;
            bmi.bmiHeader.biCompression = DesktopSwitchNative.BI_RGB;
            bmi.bmiHeader.biSizeImage = 0;
            bmi.bmiHeader.biXPelsPerMeter = 0;
            bmi.bmiHeader.biYPelsPerMeter = 0;
            bmi.bmiHeader.biClrUsed = 0;
            bmi.bmiHeader.biClrImportant = 0;
            bmi.bmiColors = 0;

            IntPtr rawBits;
            IntPtr dib = DesktopSwitchNative.CreateDIBSection(
                screenDc, ref bmi, DesktopSwitchNative.DIB_RGB_COLORS, out rawBits, IntPtr.Zero, 0);
            if (dib == IntPtr.Zero || rawBits == IntPtr.Zero)
            {
                if (dib != IntPtr.Zero) DesktopSwitchNative.DeleteObject(dib);
                DesktopSwitchNative.DeleteDC(dc);
                return false;
            }

            IntPtr prev = DesktopSwitchNative.SelectObject(dc, dib);
            if (prev == IntPtr.Zero)
            {
                DesktopSwitchNative.DeleteObject(dib);
                DesktopSwitchNative.DeleteDC(dc);
                return false;
            }

            memDc = dc;
            bmp = dib;
            oldBmp = prev;
            bits = rawBits;
            return true;
        }

        private static void StampOpaqueAlphaRows(IntPtr bits, int stridePx, int startY, int rows, int totalHeight)
        {
            if (bits == IntPtr.Zero || stridePx <= 0 || rows <= 0 || totalHeight <= 0)
            {
                return;
            }
            if (startY < 0)
            {
                rows += startY;
                startY = 0;
            }
            if (startY + rows > totalHeight)
            {
                rows = totalHeight - startY;
            }
            if (rows <= 0)
            {
                return;
            }

            DesktopSwitchNative.GdiFlush();

            int[] rowBuf = new int[stridePx];
            long rowBytes = (long)stridePx * 4L;
            long baseAddr = bits.ToInt64();
            const int alphaMask = unchecked((int)0xFF000000);
            for (int y = 0; y < rows; y++)
            {
                IntPtr rowPtr = new IntPtr(baseAddr + ((long)(startY + y) * rowBytes));
                Marshal.Copy(rowPtr, rowBuf, 0, stridePx);
                for (int x = 0; x < stridePx; x++)
                {
                    rowBuf[x] |= alphaMask;
                }
                Marshal.Copy(rowBuf, 0, rowPtr, stridePx);
            }
        }

        // ---- Slot snapshot cache (BitBlt copies of each desktop) ----

        private sealed class SlotSnapshot : IDisposable
        {
            public IntPtr Dc;
            public IntPtr Bmp;
            public IntPtr OldBmp;
            public IntPtr Bits;
            public int Width;
            public int Height;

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
                Bits = IntPtr.Zero;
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

        // Captures the live unobstructed full monitor into _slotSnapshots[key] using a
        // 32bpp top-down DIB so both work-area and taskbar strips share a single BitBlt.
        // Stamps opaque alpha (0xFF) across the taskbar rows once at capture time.
        // Reuses the existing SlotSnapshot DC+DIB when dimensions match. UI thread only.
        private bool CaptureMonitorSnapshotToCache(string key, Rectangle bounds, Rectangle workBounds)
        {
            if (_disposed || string.IsNullOrEmpty(key) || bounds.Width < 1 || bounds.Height < 1)
            {
                return false;
            }

            int w = bounds.Width;
            int h = bounds.Height;
            Rectangle tbBounds;
            bool hasTb = ComputeTaskbarBounds(bounds, workBounds, out tbBounds);
            IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
            if (screenDc == IntPtr.Zero)
            {
                return false;
            }
            SlotSnapshot newSnap = null;
            bool stored = false;
            try
            {
                SlotSnapshot snap = GetSnapshot(key);
                bool reuse = snap != null
                    && snap.Dc != IntPtr.Zero
                    && snap.Bits != IntPtr.Zero
                    && snap.Width == w
                    && snap.Height == h;
                if (reuse)
                {
                    bool reuseOk = DesktopSwitchNative.BitBlt(
                        snap.Dc, 0, 0, w, h,
                        screenDc, bounds.Left, bounds.Top,
                        DesktopSwitchNative.SRCCOPY | DesktopSwitchNative.CAPTUREBLT);
                    if (reuseOk && hasTb)
                    {
                        StampOpaqueAlphaRows(snap.Bits, w, tbBounds.Top - bounds.Top, tbBounds.Height, h);
                    }
                    return reuseOk;
                }

                IntPtr memDc;
                IntPtr bmp;
                IntPtr oldBmp;
                IntPtr bits;
                if (!CreateDib32TopDown(screenDc, w, h, out memDc, out bmp, out oldBmp, out bits))
                {
                    return false;
                }

                newSnap = new SlotSnapshot();
                newSnap.Dc = memDc;
                newSnap.Bmp = bmp;
                newSnap.OldBmp = oldBmp;
                newSnap.Bits = bits;
                newSnap.Width = w;
                newSnap.Height = h;

                bool ok = DesktopSwitchNative.BitBlt(
                    newSnap.Dc, 0, 0, w, h,
                    screenDc, bounds.Left, bounds.Top,
                    DesktopSwitchNative.SRCCOPY | DesktopSwitchNative.CAPTUREBLT);
                if (!ok)
                {
                    newSnap.Dispose();
                    newSnap = null;
                    return false;
                }
                if (hasTb)
                {
                    StampOpaqueAlphaRows(newSnap.Bits, w, tbBounds.Top - bounds.Top, tbBounds.Height, h);
                }
                StoreSnapshot(key, key, newSnap);
                stored = true;
                return true;
            }
            catch
            {
                if (newSnap != null && !stored)
                {
                    try { newSnap.Dispose(); } catch { }
                }
                return false;
            }
            finally
            {
                DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
            }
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

        // ---- Part 2: Lock-free VBlank-predicted drive resampler ----
        //
        // Single-writer (input parser thread via Drive()) / single-reader (anim thread
        // via Sample()) ring buffer of timestamped progress samples. On x64 aligned
        // long reads/writes are atomic; Thread.VolatileRead/VolatileWrite and
        // Interlocked.Exchange provide the ordering so the anim thread never samples a
        // torn slot. The anim thread interpolates/extrapolates the stored samples to a
        // predicted next-VBlank render time, which removes the 125 Hz -> 100 Hz beat
        // judder and the post-open lurch without adding any extra EMA lag.
        private sealed class DriveResampler
        {
            private const int Capacity = 64;
            private const int Mask = Capacity - 1;
            private readonly long[] _t = new long[Capacity];
            // P1-6: progress is stored as raw IEEE-754 bits in a long[] so each slot is
            // written with Thread.VolatileWrite (atomic + ordered) exactly like the
            // timestamp. On ARM64 (Windows on Prism / native ARM) an 8-byte double store
            // is NOT guaranteed atomic through a plain array element the way an aligned
            // long store is, so storing the bits avoids a torn progress read.
            private readonly long[] _pBits = new long[Capacity];
            private long _head;                 // count of samples pushed (monotonic)
            private long _inputCount;
            private long _inputIntervalSumTicks;
            private long _intervalSampleCount;  // number of deltas folded into the sum
            private long _lastPushTicks;

            // Inter-drag gaps longer than 50 ms are pauses between swipes, not a real
            // input cadence; folding them into the mean would inflate the predicted
            // VBlank delay. 50 ms in Stopwatch ticks, computed once.
            private static readonly long GapIgnoreTicks = Stopwatch.Frequency / 20L;

            public long InputCount
            {
                get { return Interlocked.Read(ref _inputCount); }
            }

            // Mean input interval in Stopwatch ticks, 0 when fewer than 2 intervals.
            public long MeanInputIntervalTicks()
            {
                long n = Interlocked.Read(ref _intervalSampleCount);
                if (n < 1) return 0;
                long sum = Interlocked.Read(ref _inputIntervalSumTicks);
                return sum / n;
            }

            // Push a new progress sample stamped with the current QPC tick. Writer side
            // (single writer: the input parser thread via Drive()). The ring is strictly
            // monotonic and never reset, so BeginInternal can never race this writer.
            public void Push(double p)
            {
                long now = Stopwatch.GetTimestamp();
                long head = Interlocked.Read(ref _head);
                int slot = (int)(head % Capacity);
                // Publish progress bits first, then the timestamp, then advance _head.
                // A reader that observes the new _head sees the matching t and pBits.
                Thread.VolatileWrite(ref _pBits[slot], BitConverter.DoubleToInt64Bits(p));
                Thread.VolatileWrite(ref _t[slot], now);
                Interlocked.Exchange(ref _head, head + 1);

                long prev = Interlocked.Exchange(ref _lastPushTicks, now);
                if (prev != 0)
                {
                    long delta = now - prev;
                    // Ignore inter-drag pauses so the mean reflects live swipe cadence.
                    if (delta > 0 && delta <= GapIgnoreTicks)
                    {
                        Interlocked.Add(ref _inputIntervalSumTicks, delta);
                        Interlocked.Increment(ref _intervalSampleCount);
                    }
                }
                Interlocked.Increment(ref _inputCount);
            }

            // Reader side: interpolate the stored samples to renderTicks within the
            // current session [minHead, head). When renderTicks is past the newest sample,
            // extrapolate using the last segment's slope (clamped to maxExtrapTicks and
            // [-MaxAbsDrive, MaxAbsDrive]) only when the segment spans <= GapIgnoreTicks.
            // Returns false when the ring has no usable sample for this session yet.
            public bool Sample(long renderTicks, long maxExtrapTicks, long minHead, out double sampledP)
            {
                sampledP = 0.0;

                // P1-6 / P1-A / P2-A: retry up to 3 times. Every slot read (including the
                // extrapolation predecessor) happens before the wrap-around check, and
                // maxWalk is capped at Capacity - 1 so maxI <= Capacity - 2 and the margin
                // (Capacity - 1 - maxI) is at least 1.
                for (int attempt = 0; attempt < 3; attempt++)
                {
                    long head = Interlocked.Read(ref _head);
                    long avail = head - minHead;
                    if (avail <= 0) return false;

                    int maxWalk = avail > (Capacity - 1) ? (Capacity - 1) : (int)avail;
                    int maxI = 0;

                    int newestSlot = (int)((head - 1) & Mask);
                    long newestT = Thread.VolatileRead(ref _t[newestSlot]);
                    double newestP = BitConverter.Int64BitsToDouble(
                        Thread.VolatileRead(ref _pBits[newestSlot]));

                    double resP = newestP;
                    if (renderTicks >= newestT)
                    {
                        if (maxWalk >= 2)
                        {
                            int prevSlot = (int)((head - 2) & Mask);
                            long prevT = Thread.VolatileRead(ref _t[prevSlot]);
                            double prevP = BitConverter.Int64BitsToDouble(
                                Thread.VolatileRead(ref _pBits[prevSlot]));
                            maxI = 1;

                            long segDenom = newestT - prevT;
                            if (prevT > 0 && segDenom > 0 && segDenom <= GapIgnoreTicks)
                            {
                                long aheadTicks = renderTicks - newestT;
                                if (aheadTicks > maxExtrapTicks) aheadTicks = maxExtrapTicks;
                                if (aheadTicks > 0)
                                {
                                    double slope = (newestP - prevP) / segDenom;
                                    resP = newestP + slope * aheadTicks;
                                    if (resP < -MaxAbsDrive) resP = -MaxAbsDrive;
                                    if (resP > MaxAbsDrive) resP = MaxAbsDrive;
                                }
                            }
                        }
                    }
                    else
                    {
                        long newerT = newestT;
                        double newerP = newestP;
                        bool bracketed = false;

                        for (int i = 1; i < maxWalk; i++)
                        {
                            int slot = (int)((head - 1 - i) & Mask);
                            long ct = Thread.VolatileRead(ref _t[slot]);
                            double cp = BitConverter.Int64BitsToDouble(
                                Thread.VolatileRead(ref _pBits[slot]));
                            maxI = i;

                            if (ct <= 0)
                            {
                                resP = newerP;
                                bracketed = true;
                                break;
                            }
                            if ((newerT - ct) > GapIgnoreTicks)
                            {
                                resP = newerP;
                                bracketed = true;
                                break;
                            }
                            if (ct <= renderTicks)
                            {
                                long denom = newerT - ct;
                                if (denom <= 0)
                                {
                                    resP = newerP;
                                }
                                else
                                {
                                    double frac = (renderTicks - ct) / (double)denom;
                                    if (frac < 0.0) frac = 0.0;
                                    if (frac > 1.0) frac = 1.0;
                                    resP = cp + (newerP - cp) * frac;
                                }
                                bracketed = true;
                                break;
                            }
                            newerT = ct;
                            newerP = cp;
                        }

                        if (!bracketed)
                        {
                            resP = newerP;
                        }
                    }

                    long headAfter = Interlocked.Read(ref _head);
                    if (headAfter >= head && (headAfter - head) < (Capacity - 1 - maxI))
                    {
                        sampledP = resP;
                        return true;
                    }
                }

                // Three torn reads in a row (extremely unlikely): no safe sample.
                return false;
            }
        }

        // ---- Part 4: compact per-frame duration collector (p50 / p95 / max ms) ----
        //
        // Single-thread (anim thread) only. Keeps up to Capacity samples; percentiles
        // are computed once on close from a copied, sorted slice so the hot path only
        // appends and tracks the running max.
        private sealed class FrameStats
        {
            private const int Capacity = 4096;
            private readonly double[] _ms = new double[Capacity];
            private int _count;
            private double _max;

            public int Count
            {
                get { return _count; }
            }

            public double MaxMs
            {
                get { return _max; }
            }

            public void Add(double ms)
            {
                if (ms < 0.0) ms = 0.0;
                if (ms > _max) _max = ms;
                if (_count < Capacity)
                {
                    _ms[_count] = ms;
                    _count++;
                }
            }

            public double Percentile(double pct)
            {
                if (_count <= 0) return 0.0;
                double[] copy = new double[_count];
                Array.Copy(_ms, copy, _count);
                Array.Sort(copy);
                double rank = pct * (_count - 1);
                int lo = (int)Math.Floor(rank);
                int hi = (int)Math.Ceiling(rank);
                if (lo < 0) lo = 0;
                if (hi > _count - 1) hi = _count - 1;
                if (lo == hi) return copy[lo];
                double frac = rank - lo;
                return copy[lo] + (copy[hi] - copy[lo]) * frac;
            }
        }

        // ---- Active Session (host form + offscreen backbuffer + anim thread) ----

        private sealed class Session
        {
            private readonly DesktopSwitchOverlay _owner;
            private readonly Rectangle _bounds;
            private readonly Rectangle _workBounds;
            private Rectangle _hostBounds;
            private int _hostW;
            private int _hostH;
            private readonly double _dpi;
            private int _slot;

            // Registry-backed desktop identity + edge availability (resolved on open).
            private string _desktopKey;
            private string _leftKey;
            private string _rightKey;
            private bool _hasLeftDesktop = true;
            private bool _hasRightDesktop = true;
            private bool _guidKnown;
            private Guid _startDesktopGuid = Guid.Empty;

            private HostForm _hostForm;
            private IntPtr _hostHwnd;

            private IntPtr _curDc, _curBmp, _curOldBmp;
            // _leftDc / _rightDc are BORROWED (owner wallpaper/fallback DC or a cached
            // SlotSnapshot.Dc) and must never be freed by the Session.
            private IntPtr _leftDc;
            private IntPtr _rightDc;

            private IntPtr _backDc, _backBmp, _backOldBmp;

            // True only when _curDc / _backDc were allocated by this Session (pool
            // unavailable). When false they are borrowed from the owner pool and the
            // owner frees them in Dispose(); TeardownVisuals must not touch them.
            private bool _ownsCurDc;
            private bool _ownsBackDc;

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
            // P2-1: release velocity handed to the settle spring. Written under _driveLock
            // in Settle() and copied into _velocity by AnimLoop on the fresh-settle edge,
            // so a drive-path _velocity write can never clobber the release velocity.
            private double _settleVelocity;
            private int _commitDir;
            private volatile bool _settling;
            private volatile bool _firstFrameReasserted;
            private long _lastDriveTicks;

            // Part 2: lock-free VBlank-predicted resampler, borrowed from the owner so
            // samples pushed by Drive() before _isOpen are preserved. Written by Drive()
            // on the input thread, read by AnimLoop.
            private readonly DriveResampler _resampler;
            // P1-6: per-session input sample baseline. The resampler is shared and never
            // reset, so per-session inSamples = _resampler.InputCount - _sessionBaseIn.
            private readonly long _sessionBaseIn;
            private readonly long _minResamplerHead;

            // Part 4: per-frame telemetry collected across the session, summarised on
            // close. All touched only on the anim thread.
            private readonly FrameStats _renderStats = new FrameStats();
            private readonly FrameStats _flushStats = new FrameStats();
            private long _lastFlushTicks;
            private ulong _dwmBaseMissed;
            private ulong _dwmBaseDropped;
            private bool _dwmBaseSet;
            private ulong _dwmMissedDelta;
            private ulong _dwmDroppedDelta;
            private bool _perfLogged;

            // ---- Part 3: zero-copy DWM thumbnail compositor state ----
            // Thumbnails are registered onto the session host HWND (already topmost,
            // layered, non-activating) so DWM composites their GPU textures with ZERO
            // bytes copied per frame. _useDwm gates the whole path: when registration
            // fails we keep the proven GDI BitBlt compositor untouched.
            private bool _useDwm;
            private IntPtr _wallpaperSrcHwnd;
            private IntPtr _thCurBg;            // current-desktop wallpaper background
            private IntPtr _thRight;            // right neighbour pane
            private IntPtr _thLeft;             // left neighbour pane
            private SnapshotSourceForm _snapLeftForm;
            private IntPtr _snapLeftHwnd;
            private SnapshotSourceForm _snapRightForm;
            private IntPtr _snapRightHwnd;
            private int _workOffsetX;
            private int _workOffsetY;

            // ---- Sliding taskbar overlay (UpdateLayeredWindow, non-activating) ----
            private readonly object _tbLock = new object();
            private volatile bool _hasTbSlide;
            private Rectangle _tbBounds;
            private int _tbSrcX;
            private int _tbSrcY;
            private int _tbW;
            private int _tbH;
            private TaskbarSlideForm _tbSlideForm;
            private IntPtr _tbSlideHwnd;
            private int _lastTbOffsetX = int.MinValue;
            private bool _tbLeftCached;
            private bool _tbRightCached;
            private IntPtr _curTbDc, _curTbBmp, _curTbOldBmp;
            private IntPtr _leftTbDc, _leftTbBmp, _leftTbOldBmp;
            private IntPtr _rightTbDc, _rightTbBmp, _rightTbOldBmp;
            private int _bgSrcX0;
            private int _bgSrcY0;
            private int _bgSrcX1;
            private int _bgSrcY1;
            private int _rightSrcX0;
            private int _rightSrcY0;
            private int _rightSrcX1;
            private int _rightSrcY1;
            private int _leftSrcX0;
            private int _leftSrcY0;
            private int _leftSrcX1;
            private int _leftSrcY1;
            private bool _leftSnapUsed;
            private bool _rightSnapUsed;
            private double _enumMs;
            private double _dwmRegLoopMs;
            private WinThumb[] _winThumbs;      // live current-desktop window thumbnails
            private int _winThumbCount;
            private int _thumbUpdateFailCount;

            // One live window's thumbnail, its visible extended-frame rect relative to
            // _hostBounds, and its visible-frame base rcSource sub-rect inside DWM's
            // thumbnail source space (for proportional horizontal & vertical crop).
            private struct WinThumb
            {
                public IntPtr Thumb;
                public int Left;
                public int Top;
                public int Right;
                public int Bottom;
                public int BaseSrcL;
                public int BaseSrcT;
                public int BaseSrcR;
                public int BaseSrcB;
            }

            // Captured once per window during EnumWindows so DWMWA_EXTENDED_FRAME_BOUNDS
            // and GetWindowRect are never queried twice.
            private struct WindowCandidate
            {
                public IntPtr Hwnd;
                public DesktopSwitchNative.RECT OuterRect;
                public int VisL;
                public int VisT;
                public int VisR;
                public int VisB;
            }

            public bool Closing
            {
                get { return _closing; }
            }

            internal void TouchDrive()
            {
                Interlocked.Exchange(ref _lastDriveTicks, Stopwatch.GetTimestamp());
            }

            public Session(DesktopSwitchOverlay owner, Rectangle bounds, Rectangle workBounds, double dpi, int startSlot)
            {
                _owner = owner;
                _resampler = owner._resampler;
                _sessionBaseIn = _resampler.InputCount;
                _minResamplerHead = Interlocked.Read(ref owner._closedResamplerHead);
                _bounds = bounds;
                _workBounds = (workBounds.Width >= 1 && workBounds.Height >= 1) ? workBounds : bounds;
                _hostBounds = _workBounds;
                _hostW = Math.Max(1, _hostBounds.Width);
                _hostH = Math.Max(1, _hostBounds.Height);
                _workOffsetX = _workBounds.Left - _bounds.Left;
                _workOffsetY = _workBounds.Top - _bounds.Top;
                _dpi = dpi <= 0 ? 1.0 : dpi;
                _slot = startSlot;
                _monW = Math.Max(1, bounds.Width);
                _monH = Math.Max(1, bounds.Height);
                // Part 1: _gap = 0 (seamless edge-to-edge slide, matching WinTrackpadFix
                // v2.1.7). The 36 px black dividing bar is gone; stride == _monW.
                _gap = 0;
                _lastAnimDriveSeq = Interlocked.Read(ref owner._driveSeq);
                _lastDriveTicks = Stopwatch.GetTimestamp();
                _prog = 0.0;
                _target = 0.0;
                _goal = 0.0;
            }

            public bool InitializeAndShow(double initialProgress, double freqMs)
            {
                // 1. Resolve desktop keys and edge availability first (needed by both DWM
                //    thumbnail registration and the GDI fallback).
                _owner.ResolveDesktopKeyAndEdges(
                    _slot, out _desktopKey, out _leftKey, out _rightKey,
                    out _hasLeftDesktop, out _hasRightDesktop, out _guidKnown, out _startDesktopGuid);

                // ResolveDesktopKeyAndEdges aligns _owner._currentSlot to the real
                // desktop index when the GUID state is known; keep Session._slot in
                // lockstep so FinishClose's _slot += commitDir advance stays accurate.
                _slot = _owner._currentSlot;

                // 2. Host starts hidden, sized to the monitor WorkArea so the real Windows
                //    taskbar stays live and anchored on the DWM path.
                _hostBounds = _workBounds;
                _hostW = Math.Max(1, _hostBounds.Width);
                _hostH = Math.Max(1, _hostBounds.Height);
                _workOffsetX = _workBounds.Left - _bounds.Left;
                _workOffsetY = _workBounds.Top - _bounds.Top;

                // Capture Point B: refresh the outgoing desktop's full-monitor snapshot
                // while _hostForm and all snapshot/taskbar forms are still hidden so both
                // work area and taskbar are captured 100% unobstructed.
                long capSnapStart = Stopwatch.GetTimestamp();
                _owner.CaptureMonitorSnapshotToCache(_desktopKey, _bounds, _workBounds);
                _owner._lastCapSnapMs = (Stopwatch.GetTimestamp() - capSnapStart) / freqMs;

                _hostForm = new HostForm(_owner.AppTitle);
                _hostForm.UseDwmDarkBg = true;
                _hostForm.Bounds = new Rectangle(_hostBounds.Left, _hostBounds.Top, _hostW, _hostH);
                _hostHwnd = _hostForm.Handle;

                int noRound = DesktopSwitchNative.DWMWCP_DONOTROUND;
                DesktopSwitchNative.DwmSetWindowAttributeInt(
                    _hostHwnd, DesktopSwitchNative.DWMWA_WINDOW_CORNER_PREFERENCE, ref noRound, 4);

                // 3. Try registering zero-copy DWM thumbnails (background + live windows)
                //    while _hostForm is hidden. Neighbour panes are created & shown
                //    immediately behind the opaque _hostForm so SnapshotSourceForm can
                //    never flash on screen, even on an empty desktop.
                _leftSnapUsed = false;
                _rightSnapUsed = false;
                _useDwm = RegisterDwmThumbnails();
                _owner._lastWins = _useDwm ? _winThumbCount : 0;
                _owner._lastLeftSnap = false;
                _owner._lastRightSnap = false;
                _owner._lastTbSlide = false;
                _owner._lastTbLeft = false;
                _owner._lastTbRight = false;

                // Seed progress from the initial gesture position so the very first
                // visible frame already matches the user's hand with no dead pause.
                // Mark driven so AnimLoop tick 1 rests at initialProgress instead of
                // running the settle spring backward toward 0.0.
                _prog = ApplyEdgeResistance(ClampProgress(initialProgress));
                _target = _prog;
                _driven = true;

                if (_useDwm)
                {
                    // Zero-flash atomic open sequence:
                    //  a) Render current desktop at p = 0.0 while _hostForm is hidden.
                    //  b) Show opaque _hostForm at HWND_TOPMOST (looks identical to desktop).
                    //  c) Create & show cached SnapshotSourceForms strictly underneath
                    //     _hostHwnd and register neighbour DWM thumbnails.
                    //  d) Initialize & show non-activating sliding taskbar overlay.
                    //  e) Render initial _prog and DwmFlush().
                    long showStart = Stopwatch.GetTimestamp();
                    RenderDwmFrame(0.0);
                    DesktopSwitchNative.SetLayeredWindowAttributes(
                        _hostHwnd, 0, 255, DesktopSwitchNative.LWA_ALPHA);
                    DesktopSwitchNative.ShowWindow(_hostHwnd, DesktopSwitchNative.SW_SHOWNOACTIVATE);
                    DesktopSwitchNative.SetWindowPos(
                        _hostHwnd,
                        DesktopSwitchNative.HWND_TOPMOST,
                        _hostBounds.Left,
                        _hostBounds.Top,
                        _hostW,
                        _hostH,
                        DesktopSwitchNative.SWP_NOACTIVATE | DesktopSwitchNative.SWP_SHOWWINDOW);
                    DesktopSwitchNative.BringWindowToTop(_hostHwnd);
                    ReassertTopmost();

                    long nRegStart = Stopwatch.GetTimestamp();
                    bool neighOk = RegisterNeighbourDwmThumbnails();
                    _dwmRegLoopMs += (Stopwatch.GetTimestamp() - nRegStart) / freqMs;

                    if (neighOk)
                    {
                        if (ComputeTaskbarBounds(_bounds, _workBounds, out _tbBounds))
                        {
                            _tbW = _tbBounds.Width;
                            _tbH = _tbBounds.Height;
                            _tbSrcX = _tbBounds.Left - _bounds.Left;
                            _tbSrcY = _tbBounds.Top - _bounds.Top;
                            bool tbOk = InitTaskbarSlide();
                            if (!tbOk)
                            {
                                DisposeTaskbarSlide();
                            }
                        }
                        RenderDwmFrame(_prog);
                        DesktopSwitchNative.DwmFlush();
                        _owner._lastCapMs = _enumMs;
                        _owner._lastRegMs = _dwmRegLoopMs;
                        _owner._lastShowMs = (Stopwatch.GetTimestamp() - showStart) / freqMs;
                        _owner._lastLeftSnap = _leftSnapUsed;
                        _owner._lastRightSnap = _rightSnapUsed;
                        _owner._lastTbSlide = _hasTbSlide;
                        _owner._lastTbLeft = _tbLeftCached;
                        _owner._lastTbRight = _tbRightCached;
                    }
                    else
                    {
                        HideOverlayWindowsAtomic();
                        DesktopSwitchNative.DwmFlush();
                        UnregisterDwmThumbnails();
                        DisposeSnapshotForms();
                        DisposeTaskbarSlide();
                        _owner._lastWins = 0;
                        _owner._lastLeftSnap = false;
                        _owner._lastRightSnap = false;
                        _owner._lastTbSlide = false;
                        _owner._lastTbLeft = false;
                        _owner._lastTbRight = false;
                        _useDwm = false;
                    }
                }

                if (!_useDwm)
                {
                    // GDI fallback: _hostForm is still hidden so CAPTUREBLT captures the
                    // unobstructed desktop. Height - 1 keeps the host just under a true
                    // fullscreen rect so Windows 11 does not suppress Win+Ctrl+Arrow
                    // during SendSwitchDesktop (matches ExposeOverlay.cs).
                    int overlayH = Math.Max(1, _monH - 1);
                    _hostForm.UseDwmDarkBg = false;
                    _hostBounds = new Rectangle(_bounds.Left, _bounds.Top, _monW, overlayH);
                    _hostW = _monW;
                    _hostH = overlayH;
                    _hostForm.Bounds = _hostBounds;

                    long capStart = Stopwatch.GetTimestamp();
                    IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
                    if (screenDc == IntPtr.Zero)
                    {
                        return false;
                    }
                    try
                    {
                        // Borrow the owner's prewarmed pool (0 MB allocated when warm).
                        // Fall back to per-session allocation only if unavailable.
                        IntPtr poolCur;
                        IntPtr poolBack;
                        if (_owner.TryGetPool(_monW, _monH, out poolCur, out poolBack))
                        {
                            _curDc = poolCur;
                            _backDc = poolBack;
                            _ownsCurDc = false;
                            _ownsBackDc = false;
                        }
                        else
                        {
                            // Claim ownership up front so a partial allocation failure
                            // still routes every created handle through TeardownVisuals.
                            _ownsCurDc = true;
                            _ownsBackDc = true;
                            _curDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                            _curBmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, _monW, _monH);
                            _backDc = DesktopSwitchNative.CreateCompatibleDC(screenDc);
                            _backBmp = DesktopSwitchNative.CreateCompatibleBitmap(screenDc, _monW, _monH);
                            if (_curDc == IntPtr.Zero || _curBmp == IntPtr.Zero
                                || _backDc == IntPtr.Zero || _backBmp == IntPtr.Zero)
                            {
                                return false;
                            }
                            _curOldBmp = DesktopSwitchNative.SelectObject(_curDc, _curBmp);
                            _backOldBmp = DesktopSwitchNative.SelectObject(_backDc, _backBmp);
                        }

                        DesktopSwitchNative.BitBlt(
                            _curDc, 0, 0, _monW, _monH,
                            screenDc, _bounds.Left, _bounds.Top,
                            DesktopSwitchNative.SRCCOPY | DesktopSwitchNative.CAPTUREBLT);

                        long afterCap = Stopwatch.GetTimestamp();
                        _owner._lastCapMs = (afterCap - capStart) / freqMs;

                        SlotSnapshot cachedLeft = _hasLeftDesktop ? _owner.GetSnapshot(_leftKey) : null;
                        SlotSnapshot cachedRight = _hasRightDesktop ? _owner.GetSnapshot(_rightKey) : null;

                        _leftDc = _hasLeftDesktop
                            ? ((cachedLeft != null && cachedLeft.Width == _monW && cachedLeft.Height == _monH)
                                ? cachedLeft.Dc
                                : _owner.GetWallpaperOrFallbackDc(screenDc, _monW, _monH))
                            : IntPtr.Zero;
                        _rightDc = _hasRightDesktop
                            ? ((cachedRight != null && cachedRight.Width == _monW && cachedRight.Height == _monH)
                                ? cachedRight.Dc
                                : _owner.GetWallpaperOrFallbackDc(screenDc, _monW, _monH))
                            : IntPtr.Zero;

                        _owner._lastRegMs = (Stopwatch.GetTimestamp() - afterCap) / freqMs;
                    }
                    finally
                    {
                        DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
                    }

                    long showStart = Stopwatch.GetTimestamp();
                    DesktopSwitchNative.SetLayeredWindowAttributes(
                        _hostHwnd, 0, 255, DesktopSwitchNative.LWA_ALPHA);
                    DesktopSwitchNative.ShowWindow(_hostHwnd, DesktopSwitchNative.SW_SHOWNOACTIVATE);
                    DesktopSwitchNative.SetWindowPos(
                        _hostHwnd,
                        DesktopSwitchNative.HWND_TOPMOST,
                        _bounds.Left,
                        _bounds.Top,
                        _monW,
                        overlayH,
                        DesktopSwitchNative.SWP_NOACTIVATE | DesktopSwitchNative.SWP_SHOWWINDOW);
                    DesktopSwitchNative.BringWindowToTop(_hostHwnd);
                    ReassertTopmost();
                    RenderAtProgress(_prog);
                    _owner._lastShowMs = (Stopwatch.GetTimestamp() - showStart) / freqMs;
                }

                _stopAnim = false;
                lock (_driveLock)
                {
                    _animActive = true;
                }
                _animThread = new Thread(AnimLoop);
                _animThread.IsBackground = true;
                _animThread.Name = _owner.AppTitle + "DesktopSwitchAnim";
                _animThread.Priority = ThreadPriority.Highest;
                _animThread.Start();
                return true;
            }

            private static SlotSnapshot CopyDc(IntPtr screenDc, IntPtr srcDc, Rectangle bounds, Rectangle workBounds)
            {
                int w = bounds.Width;
                int h = bounds.Height;
                IntPtr memDc;
                IntPtr bmp;
                IntPtr oldBmp;
                IntPtr bits;
                if (!CreateDib32TopDown(screenDc, w, h, out memDc, out bmp, out oldBmp, out bits))
                {
                    return null;
                }
                SlotSnapshot copy = new SlotSnapshot();
                copy.Dc = memDc;
                copy.Bmp = bmp;
                copy.OldBmp = oldBmp;
                copy.Bits = bits;
                copy.Width = w;
                copy.Height = h;
                DesktopSwitchNative.BitBlt(memDc, 0, 0, w, h, srcDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                Rectangle tbBounds;
                if (ComputeTaskbarBounds(bounds, workBounds, out tbBounds))
                {
                    StampOpaqueAlphaRows(bits, w, tbBounds.Top - bounds.Top, tbBounds.Height, h);
                }
                return copy;
            }

            // Copies a tbW x tbH taskbar strip into a Session-owned 32bpp top-down DIB
            // with opaque alpha stamped once, eliminating cross-thread lifetime coupling
            // with _owner._slotSnapshots during AnimLoop.
            private static bool CopyTaskbarStrip(
                IntPtr screenDc,
                IntPtr srcDc,
                int srcX,
                int srcY,
                int w,
                int h,
                out IntPtr outDc,
                out IntPtr outBmp,
                out IntPtr outOldBmp)
            {
                outDc = IntPtr.Zero;
                outBmp = IntPtr.Zero;
                outOldBmp = IntPtr.Zero;
                if (srcDc == IntPtr.Zero || w < 1 || h < 1)
                {
                    return false;
                }

                IntPtr memDc;
                IntPtr bmp;
                IntPtr oldBmp;
                IntPtr bits;
                if (!CreateDib32TopDown(screenDc, w, h, out memDc, out bmp, out oldBmp, out bits))
                {
                    return false;
                }

                bool ok = DesktopSwitchNative.BitBlt(
                    memDc, 0, 0, w, h, srcDc, srcX, srcY, DesktopSwitchNative.SRCCOPY);
                if (!ok)
                {
                    FreeDc(ref memDc, ref bmp, ref oldBmp);
                    return false;
                }

                StampOpaqueAlphaRows(bits, w, 0, h, h);
                outDc = memDc;
                outBmp = bmp;
                outOldBmp = oldBmp;
                return true;
            }

            private bool InitTaskbarSlide()
            {
                if (_tbW < 1 || _tbH < 1 || _tbSrcX < 0 || _tbSrcY < 0
                    || (_tbSrcX + _tbW) > _monW || (_tbSrcY + _tbH) > _monH)
                {
                    return false;
                }

                IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
                if (screenDc == IntPtr.Zero)
                {
                    return false;
                }
                try
                {
                    SlotSnapshot curSnap = _owner.GetSnapshot(_desktopKey);
                    bool copiedCur = false;
                    if (curSnap != null && curSnap.Dc != IntPtr.Zero
                        && curSnap.Width == _monW && curSnap.Height == _monH)
                    {
                        copiedCur = CopyTaskbarStrip(
                            screenDc, curSnap.Dc, _tbSrcX, _tbSrcY, _tbW, _tbH,
                            out _curTbDc, out _curTbBmp, out _curTbOldBmp);
                    }
                    if (!copiedCur)
                    {
                        IntPtr memDc;
                        IntPtr bmp;
                        IntPtr oldBmp;
                        IntPtr bits;
                        if (!CreateDib32TopDown(screenDc, _tbW, _tbH, out memDc, out bmp, out oldBmp, out bits))
                        {
                            return false;
                        }
                        if (!DesktopSwitchNative.BitBlt(
                            memDc, 0, 0, _tbW, _tbH,
                            screenDc, _tbBounds.Left, _tbBounds.Top,
                            DesktopSwitchNative.SRCCOPY | DesktopSwitchNative.CAPTUREBLT))
                        {
                            FreeDc(ref memDc, ref bmp, ref oldBmp);
                            return false;
                        }
                        StampOpaqueAlphaRows(bits, _tbW, 0, _tbH, _tbH);
                        _curTbDc = memDc;
                        _curTbBmp = bmp;
                        _curTbOldBmp = oldBmp;
                    }

                    if (_hasLeftDesktop
                        && !string.IsNullOrEmpty(_leftKey)
                        && !string.Equals(_leftKey, _desktopKey, StringComparison.Ordinal))
                    {
                        SlotSnapshot leftSnap = _owner.GetSnapshot(_leftKey);
                        if (leftSnap != null && leftSnap.Dc != IntPtr.Zero
                            && leftSnap.Width == _monW && leftSnap.Height == _monH)
                        {
                            _tbLeftCached = CopyTaskbarStrip(
                                screenDc, leftSnap.Dc, _tbSrcX, _tbSrcY, _tbW, _tbH,
                                out _leftTbDc, out _leftTbBmp, out _leftTbOldBmp);
                        }
                    }

                    if (_hasRightDesktop
                        && !string.IsNullOrEmpty(_rightKey)
                        && !string.Equals(_rightKey, _desktopKey, StringComparison.Ordinal))
                    {
                        SlotSnapshot rightSnap = _owner.GetSnapshot(_rightKey);
                        if (rightSnap != null && rightSnap.Dc != IntPtr.Zero
                            && rightSnap.Width == _monW && rightSnap.Height == _monH)
                        {
                            _tbRightCached = CopyTaskbarStrip(
                                screenDc, rightSnap.Dc, _tbSrcX, _tbSrcY, _tbW, _tbH,
                                out _rightTbDc, out _rightTbBmp, out _rightTbOldBmp);
                        }
                    }
                }
                finally
                {
                    DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
                }

                TaskbarSlideForm form = new TaskbarSlideForm(_owner.AppTitle, _tbW, _tbH);
                form.Bounds = _tbBounds;
                if (!form.InitResources())
                {
                    try { form.Close(); } catch { }
                    try { form.Dispose(); } catch { }
                    return false;
                }

                IntPtr hwnd = form.Handle;
                if (!form.RenderSlide(
                    _curTbDc, _leftTbDc, _rightTbDc,
                    _hasLeftDesktop, _hasRightDesktop,
                    _tbBounds.Left, _tbBounds.Top, 0, 255))
                {
                    try { form.Close(); } catch { }
                    try { form.Dispose(); } catch { }
                    return false;
                }

                lock (_tbLock)
                {
                    _tbSlideForm = form;
                    _tbSlideHwnd = hwnd;
                    _lastTbOffsetX = 0;
                    _hasTbSlide = true;
                }

                DesktopSwitchNative.ShowWindow(hwnd, DesktopSwitchNative.SW_SHOWNOACTIVATE);
                DesktopSwitchNative.SetWindowPos(
                    hwnd,
                    DesktopSwitchNative.HWND_TOPMOST,
                    _tbBounds.Left,
                    _tbBounds.Top,
                    _tbBounds.Width,
                    _tbBounds.Height,
                    DesktopSwitchNative.SWP_NOACTIVATE | DesktopSwitchNative.SWP_SHOWWINDOW);
                DesktopSwitchNative.BringWindowToTop(hwnd);
                return true;
            }

            private void RenderTaskbarSlide(int offsetX, byte alpha, bool force)
            {
                lock (_tbLock)
                {
                    if (!_hasTbSlide || _tbSlideForm == null || _tbSlideHwnd == IntPtr.Zero || _curTbDc == IntPtr.Zero)
                    {
                        return;
                    }
                    if (!force && offsetX == _lastTbOffsetX)
                    {
                        return;
                    }
                    if (_tbSlideForm.RenderSlide(
                        _curTbDc, _leftTbDc, _rightTbDc,
                        _hasLeftDesktop, _hasRightDesktop,
                        _tbBounds.Left, _tbBounds.Top, offsetX, alpha))
                    {
                        _lastTbOffsetX = offsetX;
                    }
                }
            }

            private void DisposeTaskbarSlide()
            {
                TaskbarSlideForm form;
                IntPtr curDc, curBmp, curOld;
                IntPtr leftDc, leftBmp, leftOld;
                IntPtr rightDc, rightBmp, rightOld;

                lock (_tbLock)
                {
                    _hasTbSlide = false;
                    form = _tbSlideForm;
                    _tbSlideForm = null;
                    _tbSlideHwnd = IntPtr.Zero;
                    _lastTbOffsetX = int.MinValue;
                    _tbLeftCached = false;
                    _tbRightCached = false;

                    curDc = _curTbDc; curBmp = _curTbBmp; curOld = _curTbOldBmp;
                    _curTbDc = IntPtr.Zero; _curTbBmp = IntPtr.Zero; _curTbOldBmp = IntPtr.Zero;

                    leftDc = _leftTbDc; leftBmp = _leftTbBmp; leftOld = _leftTbOldBmp;
                    _leftTbDc = IntPtr.Zero; _leftTbBmp = IntPtr.Zero; _leftTbOldBmp = IntPtr.Zero;

                    rightDc = _rightTbDc; rightBmp = _rightTbBmp; rightOld = _rightTbOldBmp;
                    _rightTbDc = IntPtr.Zero; _rightTbBmp = IntPtr.Zero; _rightTbOldBmp = IntPtr.Zero;
                }

                if (form != null)
                {
                    try { form.Close(); } catch { }
                    try { form.Dispose(); } catch { }
                }
                FreeDc(ref curDc, ref curBmp, ref curOld);
                FreeDc(ref leftDc, ref leftBmp, ref leftOld);
                FreeDc(ref rightDc, ref rightBmp, ref rightOld);
            }

            // ---- Z-order assertion ----

            // Re-stamp HWND_TOPMOST without moving, resizing, or activating so other
            // TopMost WebView2/Chromium windows opened earlier or concurrently cannot
            // float over the right "Desktop ->" pane. Verifies WS_EX_TOPMOST is intact
            // and logs once if the extended style was stripped. Called sparingly (at
            // show, on the first rendered frame, and as settle starts) rather than per
            // frame so it never steals keyboard focus or thrashes the Z-order.
            private int _topmostReasserts;

            private void ReassertTopmost()
            {
                if (_closing || _hostHwnd == IntPtr.Zero) return;
                DesktopSwitchNative.SetWindowPos(
                    _hostHwnd,
                    DesktopSwitchNative.HWND_TOPMOST,
                    0, 0, 0, 0,
                    DesktopSwitchNative.SWP_NOMOVE
                        | DesktopSwitchNative.SWP_NOSIZE
                        | DesktopSwitchNative.SWP_NOACTIVATE
                        | DesktopSwitchNative.SWP_SHOWWINDOW);

                int exStyle = DesktopSwitchNative.GetWindowLong(
                    _hostHwnd, DesktopSwitchNative.GWL_EXSTYLE);
                if ((exStyle & DesktopSwitchNative.WS_EX_TOPMOST) == 0)
                {
                    _topmostReasserts++;
                    if (_topmostReasserts <= 3)
                    {
                        _owner.Log("DesktopSwitchOverlay: WS_EX_TOPMOST missing after reassert");
                    }
                }

                if (_hasTbSlide && _tbSlideHwnd != IntPtr.Zero)
                {
                    DesktopSwitchNative.SetWindowPos(
                        _tbSlideHwnd,
                        DesktopSwitchNative.HWND_TOPMOST,
                        0, 0, 0, 0,
                        DesktopSwitchNative.SWP_NOMOVE
                            | DesktopSwitchNative.SWP_NOSIZE
                            | DesktopSwitchNative.SWP_NOACTIVATE
                            | DesktopSwitchNative.SWP_SHOWWINDOW);
                    DesktopSwitchNative.BringWindowToTop(_tbSlideHwnd);
                }
            }

            // ---- Part 3: zero-copy DWM thumbnail compositor ----

            // Register the current-desktop window thumbnails plus a wallpaper background
            // and neighbour panes onto the host HWND. Returns true when at least the
            // background registered so RenderDwmFrame can drive the slide; false keeps
            // the proven GDI path. Runs once per open on the STA UI thread.
            //
            // The background / neighbour source is the live desktop wallpaper window
            // (WorkerW behind the icons, falling back to Progman). DWM keeps its GPU
            // texture resident, so the thumbnail renders at 0 bytes/frame. Enumerates
            // visible, non-cloaked, non-minimized top-level windows in bottom-to-top
            // Z-order, intentionally keeping titled tool windows, owned dialogs, and
            // untitled non-transparent windows (filtering only overlay-owned handles).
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

            // Mirrors ExposeOverlay.ComputeThumbnailSourceRect: on Windows 11,
            // DwmUpdateThumbnailProperties with fSourceClientAreaOnly=false anchors
            // rcSource=(0,0) at outerRect.TopLeft even when DwmQueryThumbnailSourceSize
            // returns the extended-frame (visW x visH) dimensions. When !useOuterCrop,
            // shifting rcSource by (padL, padT) without clamping Right/Bottom to sz.cx/sz.cy
            // crops invisible resize borders 1:1 with zero shift or edge clipping.
            private static void ComputeBaseSourceRect(
                IntPtr thumb,
                IntPtr hwnd,
                DesktopSwitchNative.RECT outerRect,
                int visL,
                int visT,
                int visR,
                int visB,
                double monitorDpiScale,
                out int baseSrcL,
                out int baseSrcT,
                out int baseSrcR,
                out int baseSrcB)
            {
                int visW = Math.Max(1, visR - visL);
                int visH = Math.Max(1, visB - visT);
                DesktopSwitchNative.SIZE sz;
                if (DesktopSwitchNative.DwmQueryThumbnailSourceSize(thumb, out sz) != 0
                    || sz.cx <= 0 || sz.cy <= 0)
                {
                    int relL = Math.Max(0, visL - outerRect.left);
                    int relT = Math.Max(0, visT - outerRect.top);
                    baseSrcL = relL;
                    baseSrcT = relT;
                    baseSrcR = relL + visW;
                    baseSrcB = relT + visH;
                    return;
                }

                int outerW = Math.Max(1, outerRect.right - outerRect.left);
                int outerH = Math.Max(1, outerRect.bottom - outerRect.top);
                bool hasInvisibleBorder = (visL > outerRect.left || visT > outerRect.top
                    || visR < outerRect.right || visB < outerRect.bottom);
                bool matchesFrameExact = Math.Abs(sz.cx - visW) <= 2 && Math.Abs(sz.cy - visH) <= 2;
                bool matchesOuterExact = hasInvisibleBorder
                    && Math.Abs(sz.cx - outerW) <= 2 && Math.Abs(sz.cy - outerH) <= 2;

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
                        try { winDpi = DesktopSwitchNative.GetDpiForWindow(hwnd); } catch { winDpi = 0; }
                        double monDpi = monitorDpiScale * 96.0;
                        if (winDpi >= 72 && winDpi <= 480 && monDpi >= 72.0 && monDpi <= 480.0)
                        {
                            double dpiRatio = (double)winDpi / monDpi;
                            double expVisW = visW * dpiRatio;
                            double expVisH = visH * dpiRatio;
                            double expOuterW = outerW * dpiRatio;
                            double expOuterH = outerH * dpiRatio;
                            double distFrame = Math.Abs(sz.cx - expVisW) + Math.Abs(sz.cy - expVisH);
                            double distOuter = Math.Abs(sz.cx - expOuterW) + Math.Abs(sz.cy - expOuterH);
                            double tol = Math.Max(8.0, Math.Max(sz.cx, sz.cy) * 0.05);
                            if (Math.Min(distFrame, distOuter) <= tol)
                            {
                                useOuterCrop = (distOuter + 0.5 < distFrame);
                                decidedByDpi = true;
                            }
                        }
                    }

                    if (!decidedByDpi)
                    {
                        double relOuterDiff = Math.Abs((double)sz.cx / outerW - (double)sz.cy / outerH);
                        double relFrameDiff = Math.Abs((double)sz.cx / visW - (double)sz.cy / visH);
                        useOuterCrop = (relOuterDiff + 0.0005 < relFrameDiff);
                    }
                }

                if (!useOuterCrop)
                {
                    int padL = Math.Max(0, visL - outerRect.left);
                    int padT = Math.Max(0, visT - outerRect.top);
                    double sx = (double)sz.cx / visW;
                    double sy = (double)sz.cy / visH;
                    int srcL = (int)Math.Round(padL * sx);
                    int srcT = (int)Math.Round(padT * sy);
                    baseSrcL = srcL;
                    baseSrcT = srcT;
                    baseSrcR = srcL + Math.Max(1, sz.cx);
                    baseSrcB = srcT + Math.Max(1, sz.cy);
                }
                else
                {
                    double sx = (double)sz.cx / outerW;
                    double sy = (double)sz.cy / outerH;
                    baseSrcL = (int)Math.Round((visL - outerRect.left) * sx);
                    baseSrcT = (int)Math.Round((visT - outerRect.top) * sy);
                    baseSrcR = (int)Math.Round((visR - outerRect.left) * sx);
                    baseSrcB = (int)Math.Round((visB - outerRect.top) * sy);
                    ClampSourceRect(ref baseSrcL, ref baseSrcT, ref baseSrcR, ref baseSrcB, sz.cx, sz.cy);
                }
            }

            // Excludes only handles owned by this overlay session (and its UI invoker),
            // never unrelated in-process windows such as Settings.
            private bool IsOverlayOwnedHandle(IntPtr h)
            {
                if (h == IntPtr.Zero) return false;
                if (h == _hostHwnd || h == _snapLeftHwnd || h == _snapRightHwnd || h == _tbSlideHwnd) return true;
                try
                {
                    if (_hostForm != null && _hostForm.IsHandleCreated && _hostForm.Handle == h) return true;
                }
                catch { }
                try
                {
                    if (_snapLeftForm != null && _snapLeftForm.IsHandleCreated && _snapLeftForm.Handle == h) return true;
                }
                catch { }
                try
                {
                    if (_snapRightForm != null && _snapRightForm.IsHandleCreated && _snapRightForm.Handle == h) return true;
                }
                catch { }
                try
                {
                    if (_tbSlideForm != null && _tbSlideForm.IsHandleCreated && _tbSlideForm.Handle == h) return true;
                }
                catch { }
                try
                {
                    Control inv = _owner._invoker;
                    if (inv != null && !inv.IsDisposed && inv.IsHandleCreated && inv.Handle == h) return true;
                }
                catch { }
                return false;
            }

            private bool RegisterDwmThumbnails()
            {
                if (_hostHwnd == IntPtr.Zero) return false;

                IntPtr wallpaperSrc = FindWallpaperWindow();
                if (wallpaperSrc == IntPtr.Zero || !DesktopSwitchNative.IsWindow(wallpaperSrc))
                {
                    return false;
                }
                _wallpaperSrcHwnd = wallpaperSrc;

                double freqMsLocal = Stopwatch.Frequency / 1000.0;
                long t0 = Stopwatch.GetTimestamp();

                // Background: current-desktop wallpaper behind every window thumbnail.
                if (DesktopSwitchNative.DwmRegisterThumbnail(_hostHwnd, wallpaperSrc, out _thCurBg) != 0
                    || _thCurBg == IntPtr.Zero)
                {
                    _thCurBg = IntPtr.Zero;
                    UnregisterDwmThumbnails();
                    return false;
                }

                DesktopSwitchNative.SIZE bgSrcSz;
                if (DesktopSwitchNative.DwmQueryThumbnailSourceSize(_thCurBg, out bgSrcSz) != 0
                    || bgSrcSz.cx <= 0 || bgSrcSz.cy <= 0)
                {
                    UnregisterDwmThumbnails();
                    return false;
                }

                // Map _hostBounds (WorkArea) into the wallpaper window's source coordinate
                // space so both single-monitor and multi-monitor WorkerW/Progman crop 1:1.
                DesktopSwitchNative.RECT deskRect;
                if (DesktopSwitchNative.GetWindowRect(wallpaperSrc, out deskRect))
                {
                    int deskW = Math.Max(1, deskRect.right - deskRect.left);
                    int deskH = Math.Max(1, deskRect.bottom - deskRect.top);
                    double sx = (double)bgSrcSz.cx / deskW;
                    double sy = (double)bgSrcSz.cy / deskH;
                    int srcL = (int)Math.Round((_hostBounds.Left - deskRect.left) * sx);
                    int srcT = (int)Math.Round((_hostBounds.Top - deskRect.top) * sy);
                    int srcR = (int)Math.Round((_hostBounds.Right - deskRect.left) * sx);
                    int srcB = (int)Math.Round((_hostBounds.Bottom - deskRect.top) * sy);
                    ClampSourceRect(ref srcL, ref srcT, ref srcR, ref srcB, bgSrcSz.cx, bgSrcSz.cy);
                    _bgSrcX0 = srcL;
                    _bgSrcY0 = srcT;
                    _bgSrcX1 = srcR;
                    _bgSrcY1 = srcB;
                }
                else
                {
                    _bgSrcX0 = 0;
                    _bgSrcY0 = 0;
                    _bgSrcX1 = bgSrcSz.cx;
                    _bgSrcY1 = bgSrcSz.cy;
                }

                long t1 = Stopwatch.GetTimestamp();

                // Current-desktop windows, bottom-to-top so DWM stacks them correctly.
                List<WinThumb> list = new List<WinThumb>();
                int rectSize = Marshal.SizeOf(typeof(DesktopSwitchNative.RECT));
                List<WindowCandidate> topToBottom = new List<WindowCandidate>();
                DesktopSwitchNative.EnumWindows(delegate(IntPtr h, IntPtr lp)
                {
                    try
                    {
                        if (!DesktopSwitchNative.IsWindowVisible(h)) return true;
                        if (DesktopSwitchNative.IsIconic(h)) return true;
                        if (IsOverlayOwnedHandle(h)) return true;

                        string className = GetWindowClassName(h);
                        if (IsExcludedClass(className)) return true;

                        int exStyle = DesktopSwitchNative.GetWindowLong(h, DesktopSwitchNative.GWL_EXSTYLE);
                        bool isApp = (exStyle & DesktopSwitchNative.WS_EX_APPWINDOW) != 0;
                        if (!isApp)
                        {
                            bool isTool = (exStyle & DesktopSwitchNative.WS_EX_TOOLWINDOW) != 0;
                            bool isNoActivate = (exStyle & DesktopSwitchNative.WS_EX_NOACTIVATE) != 0;
                            bool isTransparent = (exStyle & DesktopSwitchNative.WS_EX_TRANSPARENT) != 0;
                            if (isNoActivate) return true;
                            if (isTool && isTransparent) return true;
                            if (isTool || isTransparent)
                            {
                                int titleLen = DesktopSwitchNative.GetWindowTextLength(h);
                                if (titleLen <= 0) return true;
                            }
                        }

                        if ((exStyle & DesktopSwitchNative.WS_EX_LAYERED) != 0)
                        {
                            uint crKey;
                            byte bAlpha;
                            uint dwFlags;
                            if (DesktopSwitchNative.GetLayeredWindowAttributes(h, out crKey, out bAlpha, out dwFlags)
                                && (dwFlags & DesktopSwitchNative.LWA_ALPHA) != 0
                                && bAlpha == 0)
                            {
                                return true;
                            }
                        }

                        int cloaked = 0;
                        if (DesktopSwitchNative.DwmGetWindowAttributeInt(h, DesktopSwitchNative.DWMWA_CLOAKED, out cloaked, 4) == 0
                            && cloaked != 0)
                        {
                            return true;
                        }

                        DesktopSwitchNative.RECT outerRect;
                        if (!DesktopSwitchNative.GetWindowRect(h, out outerRect)) return true;

                        DesktopSwitchNative.RECT frameRect;
                        if (DesktopSwitchNative.DwmGetWindowAttributeRect(
                                h, DesktopSwitchNative.DWMWA_EXTENDED_FRAME_BOUNDS, out frameRect, rectSize) != 0)
                        {
                            frameRect = outerRect;
                        }

                        int visL = Math.Max(frameRect.left, outerRect.left);
                        int visT = Math.Max(frameRect.top, outerRect.top);
                        int visR = Math.Min(frameRect.right, outerRect.right);
                        int visB = Math.Min(frameRect.bottom, outerRect.bottom);
                        if (visR <= visL || visB <= visT)
                        {
                            visL = frameRect.left;
                            visT = frameRect.top;
                            visR = frameRect.right;
                            visB = frameRect.bottom;
                        }
                        int fw = visR - visL;
                        int fh = visB - visT;
                        if (fw < DesktopSwitchNative.MinWindowSizePx || fh < DesktopSwitchNative.MinWindowSizePx)
                        {
                            return true;
                        }
                        // Keep only windows that overlap _hostBounds (WorkArea).
                        int interL = Math.Max(visL, _hostBounds.Left);
                        int interT = Math.Max(visT, _hostBounds.Top);
                        int interR = Math.Min(visR, _hostBounds.Right);
                        int interB = Math.Min(visB, _hostBounds.Bottom);
                        if (interR - interL <= 0 || interB - interT <= 0) return true;

                        WindowCandidate cand;
                        cand.Hwnd = h;
                        cand.OuterRect = outerRect;
                        cand.VisL = visL;
                        cand.VisT = visT;
                        cand.VisR = visR;
                        cand.VisB = visB;
                        topToBottom.Add(cand);
                    }
                    catch
                    {
                    }
                    return true;
                }, IntPtr.Zero);

                long t2 = Stopwatch.GetTimestamp();

                // Reverse to bottom-to-top and register each, recording its visible-frame
                // rect relative to _hostBounds and its base rcSource sub-rect.
                for (int i = topToBottom.Count - 1; i >= 0; i--)
                {
                    WindowCandidate cand = topToBottom[i];
                    IntPtr th;
                    int regHr = DesktopSwitchNative.DwmRegisterThumbnail(_hostHwnd, cand.Hwnd, out th);
                    if (regHr != 0 || th == IntPtr.Zero)
                    {
                        _owner.Log(string.Format(
                            "DesktopSwitchOverlay: DwmRegisterThumbnail failed hwnd=0x{0:X} hr=0x{1:X8}",
                            cand.Hwnd.ToInt64(),
                            regHr));
                        continue;
                    }
                    int baseSrcL;
                    int baseSrcT;
                    int baseSrcR;
                    int baseSrcB;
                    ComputeBaseSourceRect(
                        th,
                        cand.Hwnd,
                        cand.OuterRect,
                        cand.VisL,
                        cand.VisT,
                        cand.VisR,
                        cand.VisB,
                        _dpi,
                        out baseSrcL,
                        out baseSrcT,
                        out baseSrcR,
                        out baseSrcB);

                    WinThumb wt;
                    wt.Thumb = th;
                    wt.Left = cand.VisL - _hostBounds.Left;
                    wt.Top = cand.VisT - _hostBounds.Top;
                    wt.Right = cand.VisR - _hostBounds.Left;
                    wt.Bottom = cand.VisB - _hostBounds.Top;
                    wt.BaseSrcL = baseSrcL;
                    wt.BaseSrcT = baseSrcT;
                    wt.BaseSrcR = baseSrcR;
                    wt.BaseSrcB = baseSrcB;
                    list.Add(wt);
                }
                _winThumbs = list.ToArray();
                _winThumbCount = _winThumbs.Length;

                long t3 = Stopwatch.GetTimestamp();
                _enumMs = (t2 - t1) / freqMsLocal;
                _dwmRegLoopMs = ((t1 - t0) + (t3 - t2)) / freqMsLocal;
                return true;
            }

            // Registers left/right neighbour DWM thumbnails AFTER opaque _hostForm is
            // already visible at HWND_TOPMOST, so any SnapshotSourceForm placed behind
            // _hostHwnd is completely invisible (zero flash even on an empty desktop).
            private bool RegisterNeighbourDwmThumbnails()
            {
                if (_hasRightDesktop)
                {
                    if (!RegisterSingleNeighbour(
                        _rightKey,
                        out _thRight,
                        out _snapRightForm,
                        out _snapRightHwnd,
                        out _rightSrcX0,
                        out _rightSrcY0,
                        out _rightSrcX1,
                        out _rightSrcY1,
                        out _rightSnapUsed))
                    {
                        return false;
                    }
                }
                if (_hasLeftDesktop)
                {
                    if (!RegisterSingleNeighbour(
                        _leftKey,
                        out _thLeft,
                        out _snapLeftForm,
                        out _snapLeftHwnd,
                        out _leftSrcX0,
                        out _leftSrcY0,
                        out _leftSrcX1,
                        out _leftSrcY1,
                        out _leftSnapUsed))
                    {
                        return false;
                    }
                }
                return true;
            }

            private bool RegisterSingleNeighbour(
                string neighbourKey,
                out IntPtr thumb,
                out SnapshotSourceForm snapForm,
                out IntPtr snapHwnd,
                out int srcX0,
                out int srcY0,
                out int srcX1,
                out int srcY1,
                out bool usedSnap)
            {
                thumb = IntPtr.Zero;
                snapForm = null;
                snapHwnd = IntPtr.Zero;
                srcX0 = _bgSrcX0;
                srcY0 = _bgSrcY0;
                srcX1 = _bgSrcX1;
                srcY1 = _bgSrcY1;
                usedSnap = false;

                SlotSnapshot snap = _owner.GetSnapshot(neighbourKey);
                bool canUseSnap = snap != null
                    && snap.Dc != IntPtr.Zero
                    && snap.Width == _monW
                    && snap.Height == _monH
                    && _workOffsetX >= 0
                    && _workOffsetY >= 0
                    && (_workOffsetX + _hostW) <= snap.Width
                    && (_workOffsetY + _hostH) <= snap.Height
                    && !string.IsNullOrEmpty(neighbourKey)
                    && !string.Equals(neighbourKey, _desktopKey, StringComparison.Ordinal);

                if (canUseSnap)
                {
                    SnapshotSourceForm sf = null;
                    IntPtr sh = IntPtr.Zero;
                    IntPtr th = IntPtr.Zero;
                    bool kept = false;
                    try
                    {
                        sf = new SnapshotSourceForm();
                        sf.Bounds = _hostBounds;
                        sf.SetSource(snap.Dc, _workOffsetX, _workOffsetY, _hostW, _hostH);
                        sh = sf.Handle;

                        int noRound = DesktopSwitchNative.DWMWCP_DONOTROUND;
                        DesktopSwitchNative.DwmSetWindowAttributeInt(
                            sh, DesktopSwitchNative.DWMWA_WINDOW_CORNER_PREFERENCE, ref noRound, 4);

                        DesktopSwitchNative.SetWindowPos(
                            sh,
                            _hostHwnd,
                            _hostBounds.Left,
                            _hostBounds.Top,
                            _hostW,
                            _hostH,
                            DesktopSwitchNative.SWP_NOACTIVATE | DesktopSwitchNative.SWP_SHOWWINDOW);
                        sf.Invalidate();
                        DesktopSwitchNative.UpdateWindow(sh);

                        DesktopSwitchNative.SIZE snapSz;
                        int regHr = DesktopSwitchNative.DwmRegisterThumbnail(_hostHwnd, sh, out th);
                        if (regHr == 0 && th != IntPtr.Zero)
                        {
                            int qHr = DesktopSwitchNative.DwmQueryThumbnailSourceSize(th, out snapSz);
                            if (qHr != 0 || snapSz.cx <= 0 || snapSz.cy <= 0)
                            {
                                DesktopSwitchNative.DwmFlush();
                                qHr = DesktopSwitchNative.DwmQueryThumbnailSourceSize(th, out snapSz);
                            }
                            if (qHr == 0 && snapSz.cx > 0 && snapSz.cy > 0)
                            {
                                thumb = th;
                                snapForm = sf;
                                snapHwnd = sh;
                                srcX0 = 0;
                                srcY0 = 0;
                                srcX1 = snapSz.cx;
                                srcY1 = snapSz.cy;
                                usedSnap = true;
                                kept = true;
                                return true;
                            }
                            _owner.Log(string.Format(
                                "DesktopSwitchOverlay: neighbour snapshot source size unavailable after DwmFlush retry (hr=0x{0:X8} cx={1} cy={2}); falling back to wallpaper",
                                qHr, snapSz.cx, snapSz.cy));
                        }
                    }
                    catch
                    {
                    }
                    finally
                    {
                        if (!kept)
                        {
                            if (th != IntPtr.Zero)
                            {
                                try { DesktopSwitchNative.DwmUnregisterThumbnail(th); } catch { }
                            }
                            if (sf != null)
                            {
                                try { sf.ClearSource(); } catch { }
                                if (sh != IntPtr.Zero)
                                {
                                    try { DesktopSwitchNative.ShowWindow(sh, DesktopSwitchNative.SW_HIDE); } catch { }
                                }
                                try { sf.Close(); } catch { }
                                try { sf.Dispose(); } catch { }
                            }
                        }
                    }
                }

                if (_wallpaperSrcHwnd == IntPtr.Zero || !DesktopSwitchNative.IsWindow(_wallpaperSrcHwnd))
                {
                    return false;
                }
                IntPtr wallThumb;
                if (DesktopSwitchNative.DwmRegisterThumbnail(_hostHwnd, _wallpaperSrcHwnd, out wallThumb) != 0
                    || wallThumb == IntPtr.Zero)
                {
                    return false;
                }
                thumb = wallThumb;
                return true;
            }

            // Locate the live desktop wallpaper window through the owner's cached,
            // ExposeOverlay-proven resolver (Progman 0x052C -> SHELLDLL_DefView sibling
            // WorkerW, else Progman).
            private IntPtr FindWallpaperWindow()
            {
                return _owner.ResolveWallpaperHwnd();
            }

            private static string GetWindowClassName(IntPtr h)
            {
                System.Text.StringBuilder sb = new System.Text.StringBuilder(256);
                DesktopSwitchNative.GetClassName(h, sb, sb.Capacity);
                return sb.ToString();
            }

            private static bool IsExcludedClass(string cls)
            {
                if (string.IsNullOrEmpty(cls)) return false;
                if (cls == "Progman") return true;
                if (cls == "WorkerW") return true;
                if (cls == "Shell_TrayWnd") return true;
                if (cls == "Shell_SecondaryTrayWnd") return true;
                if (cls == "Windows.UI.Core.CoreWindow") return true;
                if (cls == "XamlExplorerHostIslandWindow") return true;
                if (cls == "TopLevelWindowForOverflowXamlIsland") return true;
                if (cls == "NotifyIconOverflowWindow") return true;
                if (cls == "DV2ControlHost") return true;
                if (cls == "Windows.UI.Input.InputSite.WindowClass") return true;
                if (cls == "tooltips_class32") return true;
                if (cls == "#32768") return true;
                return false;
            }

            // Per-frame GPU render: 0 bytes copied. offsetX = round(-p * _hostW) since
            // _gap == 0 (Part 1) so stride == _hostW. Positions the background, every
            // current-desktop window thumbnail (clipped both horizontally and vertically
            // with proportional rcSource crop from BaseSrc), and the revealed neighbour
            // pane. One DwmFlush per frame. No BitBlt, no GDI+, no heap allocation.
            private void RenderDwmFrame(double p)
            {
                if (_hostHwnd == IntPtr.Zero || _thCurBg == IntPtr.Zero) return;
                int offsetX = (int)Math.Round(-p * _hostW);

                // Current viewport in host space is [visL, visR); windows outside it are
                // hidden and those straddling the edge are proportionally cropped.
                int visL = Math.Max(0, offsetX);
                int visR = Math.Min(_hostW, offsetX + _hostW);

                // Background: slide the monitor's wallpaper slice with the current desktop,
                // clamped to [0, _hostW] with a proportional crop inside [_bgSrcX0.._bgSrcX1].
                UpdateThumbClamped(_thCurBg, offsetX, offsetX + _hostW, _bgSrcX0, _bgSrcY0, _bgSrcX1, _bgSrcY1);

                // Current-desktop window thumbnails.
                if (_winThumbs != null)
                {
                    for (int i = 0; i < _winThumbCount; i++)
                    {
                        WinThumb w = _winThumbs[i];
                        int dstL = w.Left + offsetX;
                        int dstR = w.Right + offsetX;
                        int dstT = w.Top;
                        int dstB = w.Bottom;
                        int dstW = dstR - dstL;
                        int dstH = dstB - dstT;
                        int clipL = Math.Max(dstL, visL);
                        int clipR = Math.Min(dstR, visR);
                        int clipT = Math.Max(dstT, 0);
                        int clipB = Math.Min(dstB, _hostH);
                        if (clipR <= clipL || clipB <= clipT || dstW <= 0 || dstH <= 0)
                        {
                            HideThumb(w.Thumb);
                            continue;
                        }
                        // Proportional rcSource crop for both horizontal and vertical
                        // clipping against the visible-frame base source rect.
                        double fl = (clipL - dstL) / (double)dstW;
                        double fr = (clipR - dstL) / (double)dstW;
                        double ft = (clipT - dstT) / (double)dstH;
                        double fb = (clipB - dstT) / (double)dstH;
                        int baseW = w.BaseSrcR - w.BaseSrcL;
                        int baseH = w.BaseSrcB - w.BaseSrcT;
                        int sL = w.BaseSrcL + (int)Math.Round(fl * baseW);
                        int sR = w.BaseSrcL + (int)Math.Round(fr * baseW);
                        int sT = w.BaseSrcT + (int)Math.Round(ft * baseH);
                        int sB = w.BaseSrcT + (int)Math.Round(fb * baseH);
                        if (sL < w.BaseSrcL) sL = w.BaseSrcL;
                        if (sR > w.BaseSrcR) sR = w.BaseSrcR;
                        if (sT < w.BaseSrcT) sT = w.BaseSrcT;
                        if (sB > w.BaseSrcB) sB = w.BaseSrcB;
                        if (sR <= sL || sB <= sT)
                        {
                            HideThumb(w.Thumb);
                            continue;
                        }
                        UpdateThumbExplicit(w.Thumb, clipL, clipT, clipR, clipB, sL, sT, sR, sB);
                    }
                }

                // Right neighbour reveals when sliding left (offsetX < 0).
                if (_thRight != IntPtr.Zero)
                {
                    if (offsetX < 0)
                    {
                        UpdateThumbClamped(_thRight, offsetX + _hostW, offsetX + 2 * _hostW, _rightSrcX0, _rightSrcY0, _rightSrcX1, _rightSrcY1);
                    }
                    else
                    {
                        HideThumb(_thRight);
                    }
                }

                // Left neighbour reveals when sliding right (offsetX > 0).
                if (_thLeft != IntPtr.Zero)
                {
                    if (offsetX > 0)
                    {
                        UpdateThumbClamped(_thLeft, offsetX - _hostW, offsetX, _leftSrcX0, _leftSrcY0, _leftSrcX1, _leftSrcY1);
                    }
                    else
                    {
                        HideThumb(_thLeft);
                    }
                }

                // Sliding taskbar strip stays in 100% pixel lockstep with _hostForm.
                if (_hasTbSlide)
                {
                    RenderTaskbarSlide(offsetX, 255, false);
                }
            }

            // Position a full-pane wallpaper thumbnail whose logical destination is
            // [logicalL, logicalR], clamped to the host [0, _hostW] viewport with a
            // proportional rcSource crop inside [srcX0, srcX1] x [srcY0, srcY1].
            private void UpdateThumbClamped(IntPtr thumb, int logicalL, int logicalR, int srcX0, int srcY0, int srcX1, int srcY1)
            {
                int span = logicalR - logicalL;
                if (span <= 0) { HideThumb(thumb); return; }
                int clipL = Math.Max(logicalL, 0);
                int clipR = Math.Min(logicalR, _hostW);
                if (clipR - clipL <= 0) { HideThumb(thumb); return; }
                int totalSrc = srcX1 - srcX0;
                if (totalSrc <= 0 || srcY1 <= srcY0) { HideThumb(thumb); return; }
                double fl = (clipL - logicalL) / (double)span;
                double fr = (clipR - logicalL) / (double)span;
                int sL = srcX0 + (int)Math.Round(fl * totalSrc);
                int sR = srcX0 + (int)Math.Round(fr * totalSrc);
                if (sL < srcX0) sL = srcX0;
                if (sR > srcX1) sR = srcX1;
                if (sR - sL <= 0) { HideThumb(thumb); return; }
                UpdateThumbExplicit(thumb, clipL, 0, clipR, _hostH, sL, srcY0, sR, srcY1);
            }

            private void UpdateThumbExplicit(IntPtr thumb, int dL, int dT, int dR, int dB, int sL, int sT, int sR, int sB)
            {
                if (thumb == IntPtr.Zero) return;
                DesktopSwitchNative.DWM_THUMBNAIL_PROPERTIES props = new DesktopSwitchNative.DWM_THUMBNAIL_PROPERTIES();
                props.dwFlags = DesktopSwitchNative.DWM_TNP_RECTDESTINATION
                    | DesktopSwitchNative.DWM_TNP_RECTSOURCE
                    | DesktopSwitchNative.DWM_TNP_OPACITY
                    | DesktopSwitchNative.DWM_TNP_VISIBLE
                    | DesktopSwitchNative.DWM_TNP_SOURCECLIENTAREAONLY;
                props.rcDestination.left = dL;
                props.rcDestination.top = dT;
                props.rcDestination.right = dR;
                props.rcDestination.bottom = dB;
                props.rcSource.left = sL;
                props.rcSource.top = sT;
                props.rcSource.right = sR;
                props.rcSource.bottom = sB;
                props.opacity = 255;
                props.fVisible = true;
                props.fSourceClientAreaOnly = false;
                int hr = DesktopSwitchNative.DwmUpdateThumbnailProperties(thumb, ref props);
                if (hr != 0)
                {
                    int failCount = Interlocked.Increment(ref _thumbUpdateFailCount);
                    if (failCount <= 5)
                    {
                        _owner.Log(string.Format(
                            "DesktopSwitchOverlay: DwmUpdateThumbnailProperties failed thumb=0x{0:X} hr=0x{1:X8} (count={2})",
                            thumb.ToInt64(),
                            hr,
                            failCount));
                    }
                }
            }

            private void HideThumb(IntPtr thumb)
            {
                if (thumb == IntPtr.Zero) return;
                DesktopSwitchNative.DWM_THUMBNAIL_PROPERTIES props = new DesktopSwitchNative.DWM_THUMBNAIL_PROPERTIES();
                props.dwFlags = DesktopSwitchNative.DWM_TNP_VISIBLE;
                props.fVisible = false;
                DesktopSwitchNative.DwmUpdateThumbnailProperties(thumb, ref props);
            }

            private void UnregisterDwmThumbnails()
            {
                if (_winThumbs != null)
                {
                    for (int i = 0; i < _winThumbCount; i++)
                    {
                        if (_winThumbs[i].Thumb != IntPtr.Zero)
                        {
                            try { DesktopSwitchNative.DwmUnregisterThumbnail(_winThumbs[i].Thumb); } catch { }
                        }
                    }
                    _winThumbs = null;
                    _winThumbCount = 0;
                }
                if (_thCurBg != IntPtr.Zero)
                {
                    try { DesktopSwitchNative.DwmUnregisterThumbnail(_thCurBg); } catch { }
                    _thCurBg = IntPtr.Zero;
                }
                if (_thRight != IntPtr.Zero)
                {
                    try { DesktopSwitchNative.DwmUnregisterThumbnail(_thRight); } catch { }
                    _thRight = IntPtr.Zero;
                }
                if (_thLeft != IntPtr.Zero)
                {
                    try { DesktopSwitchNative.DwmUnregisterThumbnail(_thLeft); } catch { }
                    _thLeft = IntPtr.Zero;
                }
            }

            // ---- Per-frame paint ----

            // Pure-GDI clipped compositor: only the visible strips of the current and
            // neighbour desktops are BitBlt'd, with the gap filled by the cached solid
            // brush. Zero managed allocations, zero GDI+ FillRectangle per frame. Every
            // source/dest rect is clamped so BitBlt never reads out of bounds even when
            // |p| > 1.0.
            private void RenderAtProgress(double p)
            {
                if (_backDc == IntPtr.Zero || _curDc == IntPtr.Zero || _hostHwnd == IntPtr.Zero)
                {
                    return;
                }

                int stride = _monW + _gap;
                int offsetX = (int)Math.Round(-p * stride);

                IntPtr winDc = DesktopSwitchNative.GetDC(_hostHwnd);
                if (winDc == IntPtr.Zero)
                {
                    return;
                }
                try
                {
                    if (offsetX == 0)
                    {
                        // Rest frame: straight copy of the current desktop to the window,
                        // skipping _backDc entirely.
                        DesktopSwitchNative.BitBlt(winDc, 0, 0, _monW, _monH, _curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                        return;
                    }

                    if (offsetX < 0)
                    {
                        // Sliding left, revealing the right neighbour.
                        int curVisW = _monW + offsetX;
                        if (curVisW > _monW) curVisW = _monW;
                        if (curVisW > 0)
                        {
                            DesktopSwitchNative.BitBlt(_backDc, 0, 0, curVisW, _monH, _curDc, -offsetX, 0, DesktopSwitchNative.SRCCOPY);
                        }

                        int gapL = Math.Max(0, curVisW);
                        int gapR = Math.Min(_monW, curVisW + _gap);
                        if (gapR > gapL)
                        {
                            DesktopSwitchNative.RECT gapRect;
                            gapRect.left = gapL;
                            gapRect.top = 0;
                            gapRect.right = gapR;
                            gapRect.bottom = _monH;
                            DesktopSwitchNative.FillRect(_backDc, ref gapRect, _owner.GapBrush);
                        }

                        int nextX = offsetX + stride;
                        int nextSrcX = nextX < 0 ? -nextX : 0;
                        int nextDstX = nextX < 0 ? 0 : nextX;
                        int nextVisW = _monW - nextDstX;
                        if (nextVisW > _monW - nextSrcX) nextVisW = _monW - nextSrcX;
                        if (nextVisW > 0 && _rightDc != IntPtr.Zero)
                        {
                            DesktopSwitchNative.BitBlt(_backDc, nextDstX, 0, nextVisW, _monH, _rightDc, nextSrcX, 0, DesktopSwitchNative.SRCCOPY);
                        }
                        else if (nextVisW > 0)
                        {
                            DesktopSwitchNative.RECT fillRect;
                            fillRect.left = nextDstX;
                            fillRect.top = 0;
                            fillRect.right = nextDstX + nextVisW;
                            fillRect.bottom = _monH;
                            DesktopSwitchNative.FillRect(_backDc, ref fillRect, _owner.GapBrush);
                        }

                        // p > 1.0 overshoot: the neighbour has scrolled fully past its
                        // left edge, so paint the uncovered tail with the gap colour
                        // instead of leaving stale _backDc pixels smearing the right edge.
                        // Only on genuine overshoot (nextX < 0); when 0 < -offsetX <= _gap,
                        // nextX >= _monW and _curDc + gap already cover [0, _monW).
                        if (nextX < 0)
                        {
                            int tailL = nextVisW > 0 ? nextDstX + nextVisW : 0;
                            if (tailL < 0) tailL = 0;
                            if (tailL > _monW) tailL = _monW;
                            if (tailL < _monW)
                            {
                                DesktopSwitchNative.RECT tailRect;
                                tailRect.left = tailL;
                                tailRect.top = 0;
                                tailRect.right = _monW;
                                tailRect.bottom = _monH;
                                DesktopSwitchNative.FillRect(_backDc, ref tailRect, _owner.GapBrush);
                            }
                        }

                        DesktopSwitchNative.BitBlt(winDc, 0, 0, _monW, _monH, _backDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    }
                    else
                    {
                        // offsetX > 0: sliding right, revealing the left neighbour (mirror).
                        int curVisW = _monW - offsetX;
                        if (curVisW > _monW) curVisW = _monW;
                        if (curVisW > 0)
                        {
                            int dst = offsetX;
                            if (dst > _monW) dst = _monW;
                            int w = _monW - dst;
                            if (w > 0)
                            {
                                DesktopSwitchNative.BitBlt(_backDc, dst, 0, w, _monH, _curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                            }
                        }

                        int gapR = Math.Min(_monW, offsetX);
                        int gapL = Math.Max(0, offsetX - _gap);
                        if (gapR > gapL)
                        {
                            DesktopSwitchNative.RECT gapRect;
                            gapRect.left = gapL;
                            gapRect.top = 0;
                            gapRect.right = gapR;
                            gapRect.bottom = _monH;
                            DesktopSwitchNative.FillRect(_backDc, ref gapRect, _owner.GapBrush);
                        }

                        // p < -1.0 mirror overshoot: the left neighbour has scrolled fully
                        // past its right edge. leftX is where the neighbour's right edge now
                        // sits; everything left of it must be filled or re-blitted so no
                        // stale _backDc pixels remain on the left.
                        int leftX = offsetX - stride;
                        if (leftX > 0)
                        {
                            int gapFillR = Math.Min(_monW, leftX);
                            if (gapFillR > 0)
                            {
                                DesktopSwitchNative.RECT leftFill;
                                leftFill.left = 0;
                                leftFill.top = 0;
                                leftFill.right = gapFillR;
                                leftFill.bottom = _monH;
                                DesktopSwitchNative.FillRect(_backDc, ref leftFill, _owner.GapBrush);
                            }
                            if (leftX < _monW)
                            {
                                int w = _monW - leftX;
                                if (_leftDc != IntPtr.Zero)
                                {
                                    DesktopSwitchNative.BitBlt(_backDc, leftX, 0, w, _monH, _leftDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                                }
                                else
                                {
                                    DesktopSwitchNative.RECT edgeFill;
                                    edgeFill.left = leftX;
                                    edgeFill.top = 0;
                                    edgeFill.right = _monW;
                                    edgeFill.bottom = _monH;
                                    DesktopSwitchNative.FillRect(_backDc, ref edgeFill, _owner.GapBrush);
                                }
                            }
                        }
                        else
                        {
                            int nextVisW = Math.Min(_monW, gapL);
                            if (nextVisW > 0 && _leftDc != IntPtr.Zero)
                            {
                                DesktopSwitchNative.BitBlt(_backDc, 0, 0, nextVisW, _monH, _leftDc, _monW - nextVisW, 0, DesktopSwitchNative.SRCCOPY);
                            }
                            else if (nextVisW > 0)
                            {
                                DesktopSwitchNative.RECT fillRect;
                                fillRect.left = 0;
                                fillRect.top = 0;
                                fillRect.right = nextVisW;
                                fillRect.bottom = _monH;
                                DesktopSwitchNative.FillRect(_backDc, ref fillRect, _owner.GapBrush);
                            }
                        }

                        DesktopSwitchNative.BitBlt(winDc, 0, 0, _monW, _monH, _backDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    }
                }
                finally
                {
                    DesktopSwitchNative.ReleaseDC(_hostHwnd, winDc);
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

            private static double ClampProgress(double p)
            {
                return ClampProgressStatic(p);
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
                    // Log exactly once per settle: only on the not-settling -> settling
                    // transition so a second Settle() call can never emit a duplicate line.
                    if (!_settling)
                    {
                        if (commitDir != 0)
                        {
                            _owner.Log(string.Format("DesktopSwitchOverlay: settle COMMIT dir={0} vel={1:F2}", commitDir > 0 ? "+1" : "-1", releaseVelocity));
                        }
                        else
                        {
                            _owner.Log(string.Format("DesktopSwitchOverlay: settle CANCEL vel={0:F2}", releaseVelocity));
                        }
                    }
                    _driven = false;
                    _settling = true;
                    _commitDir = commitDir;
                    _goal = (double)commitDir;
                    _settleVelocity = releaseVelocity;
                    _settleSeq++;
                    WakeAnimLocked();
                }
                // Settle runs on the STA UI thread that owns the host window; re-stamp
                // topmost once as the settle begins so the committed pane stays above
                // any browser window that grabbed the foreground during the drag.
                ReassertTopmost();
            }

            // ---- Animation thread ----

            private void AnimLoop()
            {
                Stopwatch watch = Stopwatch.StartNew();
                long lastTicks = watch.ElapsedTicks;
                double freq = Stopwatch.Frequency;

                // Best-effort: register the animation thread with MMCSS "Games" and drop
                // the system timer period to 1 ms so _animWake.Wait granularity is tight
                // during a live swipe. Both are reverted in the finally below.
                IntPtr mmcssHandle = IntPtr.Zero;
                bool timerPeriodSet = false;
                try
                {
                    uint taskIdx = 0;
                    mmcssHandle = DesktopSwitchNative.AvSetMmThreadCharacteristicsW("Games", ref taskIdx);
                }
                catch
                {
                    mmcssHandle = IntPtr.Zero;
                }
                try
                {
                    if (DesktopSwitchNative.timeBeginPeriod(1) == 0)
                    {
                        timerPeriodSet = true;
                    }
                }
                catch
                {
                    timerPeriodSet = false;
                }

                bool watchdogTriggered = false;
                try
                {
                    while (!_stopAnim && !_closing)
                    {
                        bool shouldSleep = false;
                        bool isDriven = false;
                        bool isSettling = false;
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
                            // P2-1: adopt the release velocity exactly once, on the
                            // not-settling -> settling edge, so the settle spring starts
                            // from the finger's release speed instead of a drive-path value.
                            if (hasFreshSettle)
                            {
                                _velocity = _settleVelocity;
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
                            isSettling = _settling;
                        }

                        // Idle-drag anti-stuck watchdog: a dropped button-UP right after
                        // BeginDrag() (so EndDrag never arrives) would otherwise freeze the
                        // "Desktop ->" curtain on screen forever. This is intentionally not
                        // gated on isDriven and runs before the sleep check so even a stuck
                        // session that has gone idle gets auto-cancelled back to 0.
                        if (!isSettling && !watchdogTriggered
                            && (Stopwatch.GetTimestamp() - Interlocked.Read(ref _lastDriveTicks))
                                > Stopwatch.Frequency * 15L)
                        {
                            watchdogTriggered = true;
                            _owner.Log("DesktopSwitchOverlay: idle-drag watchdog timeout (15s) -> auto-cancel");
                            _owner.PostToUi(delegate
                            {
                                if (!_closing && !_settling)
                                {
                                    Settle(0, 0.0);
                                }
                            });
                        }

                        if (shouldSleep)
                        {
                            if (_stopAnim || _closing) break;
                            try { _animWake.Wait(120); }
                            catch (ObjectDisposedException) { break; }
                            lastTicks = watch.ElapsedTicks;
                            // P2-2: an idle wait is not a rendered-frame interval, so reset
                            // the flush baseline; otherwise the next frame's flushMs would
                            // include the whole idle gap and inflate flushMs(max).
                            _lastFlushTicks = 0;
                            continue;
                        }

                        long now = watch.ElapsedTicks;
                        double rawDt = (now - lastTicks) / freq;
                        lastTicks = now;
                        if (rawDt < 0.001) rawDt = 1.0 / 60.0;
                        if (rawDt > 0.05) rawDt = 0.05;

                        // P2-2: query DWM composition timing ONCE per frame and reuse the
                        // single struct for both the VBlank prediction and the frame-stats
                        // accumulation, instead of two DwmGetCompositionTimingInfo calls.
                        DesktopSwitchNative.DWM_TIMING_INFO frameTi = new DesktopSwitchNative.DWM_TIMING_INFO();
                        frameTi.cbSize = (uint)Marshal.SizeOf(typeof(DesktopSwitchNative.DWM_TIMING_INFO));
                        bool haveTi = DesktopSwitchNative.DwmGetCompositionTimingInfo(IntPtr.Zero, ref frameTi) == 0;

                        bool reachedRest = false;
                        if (isDriven)
                        {
                            // Part 2: predict the next VBlank and sample the resampler at
                            // that render time, so the slide tracks the finger 1:1 with
                            // no 125 Hz -> 100 Hz beat judder and no post-open lurch. The
                            // sampled position is assigned straight to _prog after edge
                            // resistance; Spring1D is reserved for settle/commit/cancel.
                            double sampledP;
                            if (SampleAtPredictedVBlank(haveTi, ref frameTi, out sampledP))
                            {
                                double prev = _prog;
                                _prog = ApplyEdgeResistance(sampledP);
                                if (rawDt > 0.0) _velocity = (_prog - prev) / rawDt;
                            }
                            else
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
                                    double alpha = 1.0 - Math.Exp(-180.0 * rawDt);
                                    double step = diff * alpha;
                                    _velocity = _velocity * 0.55 + (step / rawDt) * 0.45;
                                    _prog += step;
                                }
                            }
                            if (_prog < -MaxAbsDrive) _prog = -MaxAbsDrive;
                            if (_prog > MaxAbsDrive) _prog = MaxAbsDrive;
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

                        // Part 4: measure per-frame render duration.
                        long renderStart = Stopwatch.GetTimestamp();
                        if (_useDwm)
                        {
                            RenderDwmFrame(_prog);
                        }
                        else
                        {
                            RenderAtProgress(_prog);
                        }
                        double freqMsLocal = Stopwatch.Frequency / 1000.0;
                        _renderStats.Add((Stopwatch.GetTimestamp() - renderStart) / freqMsLocal);

                        // Re-stamp topmost exactly once, on the first rendered animation
                        // frame, so a TopMost browser window that appeared between Show()
                        // and the first drive cannot sit above the sliding curtain.
                        if (!_firstFrameReasserted)
                        {
                            _firstFrameReasserted = true;
                            _owner.PostToUi(new Action(ReassertTopmost));
                        }

                        if (isSettling && reachedRest)
                        {
                            int dir;
                            lock (_driveLock)
                            {
                                dir = _commitDir;
                            }
                            _owner.PostToUi(delegate { FinishClose(dir); });
                            return;
                        }

                        if (reachedRest && !isSettling)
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

                        // Part 4: measure DwmFlush interval and sample DWM frame stats.
                        long flushNow = Stopwatch.GetTimestamp();
                        if (_lastFlushTicks != 0)
                        {
                            double freqMsF = Stopwatch.Frequency / 1000.0;
                            _flushStats.Add((flushNow - _lastFlushTicks) / freqMsF);
                        }
                        _lastFlushTicks = flushNow;
                        AccumulateDwmFrameStats(haveTi, ref frameTi);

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
                finally
                {
                    if (timerPeriodSet)
                    {
                        try { DesktopSwitchNative.timeEndPeriod(1); }
                        catch { }
                    }
                    if (mmcssHandle != IntPtr.Zero)
                    {
                        try { DesktopSwitchNative.AvRevertMmThreadCharacteristics(mmcssHandle); }
                        catch { }
                    }
                }
            }

            // Part 2: query DWM composition timing, predict the next VBlank's QPC tick,
            // subtract the input-latency-derived delay, and sample the resampler at that
            // render time. Returns false when no usable input sample exists yet so the
            // caller keeps its exponential follow as a safety net.
            private bool SampleAtPredictedVBlank(bool haveTi, ref DesktopSwitchNative.DWM_TIMING_INFO ti, out double sampledP)
            {
                sampledP = 0.0;
                long freq = Stopwatch.Frequency;

                // Refresh the mean VBlank period from the shared DWM timing struct
                // (fallback: 100 Hz estimate).
                long periodTicks = freq / 100L;
                long nextVBlankQpc = 0;
                if (haveTi && ti.qpcRefreshPeriod > 0)
                {
                    periodTicks = (long)ti.qpcRefreshPeriod;
                    nextVBlankQpc = (long)ti.qpcVBlank;
                }

                // Predicted next VBlank: the reported VBlank QPC plus one period, rolled
                // forward until it is at or after now. Stopwatch.GetTimestamp() shares the
                // QPC source on x64, so the two tick domains compare directly.
                long now = Stopwatch.GetTimestamp();
                long predictedVBlank;
                if (nextVBlankQpc > 0 && periodTicks > 0)
                {
                    predictedVBlank = nextVBlankQpc;
                    if (predictedVBlank < now)
                    {
                        long steps = ((now - predictedVBlank) / periodTicks) + 1;
                        predictedVBlank += steps * periodTicks;
                    }
                }
                else
                {
                    predictedVBlank = now + periodTicks;
                }

                // delayTicks = clamp(1.25 * meanInputInterval, 3 ms .. 12 ms).
                long meanInput = _resampler.MeanInputIntervalTicks();
                double msToTicks = freq / 1000.0;
                long minDelay = (long)(3.0 * msToTicks);
                long maxDelay = (long)(12.0 * msToTicks);
                long delayTicks = (long)(1.25 * meanInput);
                if (delayTicks < minDelay) delayTicks = minDelay;
                if (delayTicks > maxDelay) delayTicks = maxDelay;

                long maxExtrapTicks = (long)(12.0 * msToTicks);
                long renderTicks = predictedVBlank - delayTicks;

                return _resampler.Sample(renderTicks, maxExtrapTicks, _minResamplerHead, out sampledP);
            }

            // Part 4: fold the running DWM cFramesMissed / cFramesDropped counters into
            // per-session deltas. Both counters are valid only after a second timing
            // call, so the first observation seeds the baseline.
            private void AccumulateDwmFrameStats(bool haveTi, ref DesktopSwitchNative.DWM_TIMING_INFO ti)
            {
                if (!haveTi)
                {
                    return;
                }
                if (!_dwmBaseSet)
                {
                    _dwmBaseMissed = ti.cFramesMissed;
                    _dwmBaseDropped = ti.cFramesDropped;
                    _dwmBaseSet = true;
                    return;
                }
                if (ti.cFramesMissed >= _dwmBaseMissed)
                {
                    _dwmMissedDelta = ti.cFramesMissed - _dwmBaseMissed;
                }
                if (ti.cFramesDropped >= _dwmBaseDropped)
                {
                    _dwmDroppedDelta = ti.cFramesDropped - _dwmBaseDropped;
                }
            }

            // Part 4: emit the one-line per-session perf summary. Called once on close.
            private void LogPerfSummary()
            {
                _owner.Log(string.Format(
                    "DesktopSwitchOverlay: perf frames={0} renderMs(p50={1:F2}/p95={2:F2}/max={3:F2}) flushMs(p50={4:F2}/p95={5:F2}/max={6:F2}) inSamples={7} dwmMissed={8} dwmDropped={9}",
                    _renderStats.Count,
                    _renderStats.Percentile(0.50), _renderStats.Percentile(0.95), _renderStats.MaxMs,
                    _flushStats.Percentile(0.50), _flushStats.Percentile(0.95), _flushStats.MaxMs,
                    _resampler.InputCount - _sessionBaseIn, _dwmMissedDelta, _dwmDroppedDelta));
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
                        if (_useDwm)
                        {
                            RenderDwmFrame((double)commitDir);
                            DesktopSwitchNative.DwmFlush();
                        }
                        else
                        {
                            RenderAtProgress((double)commitDir);
                        }
                        DesktopSwitchNative.SetLayeredWindowAttributes(
                            _hostHwnd, 0, 255, DesktopSwitchNative.LWA_ALPHA);

                        bool wantRight = commitDir > 0;

                        // Primary: Windows 11 24H2/25H2 COM switch. Falls back to the
                        // Win+Ctrl+Arrow SendInput chord only when COM is unsupported or
                        // errored on this build (older Windows 10 / 22H2 / 23H2 IID).
                        bool comHandled;
                        bool comSwitched;
                        bool atEdge;
                        string comDiag;
                        DesktopSwitchNative.TrySwitchDesktopCom(
                            wantRight, out comHandled, out comSwitched, out atEdge, out comDiag);

                        string mode;
                        uint sent = 0;
                        int err = 0;
                        int cbSize = 0;
                        if (comHandled)
                        {
                            mode = "COM";
                        }
                        else
                        {
                            mode = "SendInput";
                            try
                            {
                                DesktopSwitchNative.SendSwitchDesktop(wantRight, out sent, out err, out cbSize);
                            }
                            catch (Exception sendEx)
                            {
                                err = -1;
                                _owner.Log("DesktopSwitchOverlay: SendSwitchDesktop threw: " + sendEx.ToString());
                            }
                        }

                        // Confirm the switch actually happened before advancing the slot.
                        // Poll the virtual-desktop registry state underneath the opaque
                        // curtain; only commit the slot counter once the current GUID
                        // changed. When COM already switched this resolves in <= 15-30ms;
                        // when at the real OS edge no switch is expected. Fall back to a
                        // fixed sleep when GUID tracking is off.
                        bool switched = false;
                        Guid finalGuid = _startDesktopGuid;
                        if (comHandled && atEdge)
                        {
                            // Already at the leftmost / rightmost desktop: nothing moved.
                            switched = false;
                            Guid edgeId;
                            Guid[] edgeAll;
                            if (ReadVirtualDesktopState(out edgeId, out edgeAll) && edgeId != Guid.Empty)
                            {
                                finalGuid = edgeId;
                            }
                        }
                        else if (_guidKnown && _startDesktopGuid != Guid.Empty)
                        {
                            // COM path confirms fast: poll every 5 ms up to 120 ms and
                            // break the instant the GUID changes, then let DWM settle its
                            // uncloak for 16 ms. The slower 15 ms / 320 ms poll is kept
                            // only for the SendInput fallback where the chord lands late.
                            int pollStep = comSwitched ? 5 : 15;
                            int pollMax = comSwitched ? 120 : 320;
                            int waited = 0;
                            while (waited < pollMax)
                            {
                                Thread.Sleep(pollStep);
                                waited += pollStep;
                                Guid nowId;
                                Guid[] nowAll;
                                if (ReadVirtualDesktopState(out nowId, out nowAll)
                                    && nowId != Guid.Empty)
                                {
                                    finalGuid = nowId;
                                    if (nowId != _startDesktopGuid)
                                    {
                                        switched = true;
                                        break;
                                    }
                                }
                            }
                            if (switched && comSwitched)
                            {
                                Thread.Sleep(16);
                            }
                        }
                        else
                        {
                            Thread.Sleep(CommitWaitMs);
                            switched = true;
                        }

                        if (!switched && comSwitched) switched = true;

                        _owner.Log(string.Format("DesktopSwitchOverlay: commit mode={0} right={1} switched={2} start={3} final={4} comDiag={5} sent={6}/6 cbSize={7} err={8}", mode, wantRight, switched, _startDesktopGuid, finalGuid, comDiag, sent, cbSize, err));

                        if (switched)
                        {
                            _slot += commitDir;
                            _owner._currentSlot = _slot;
                        }

                        // Atomic hide on DWM snapshot sessions so neither snapshot window
                        // nor dark host background nor taskbar slide can ever flash on close.
                        if (_useDwm && (_snapLeftHwnd != IntPtr.Zero || _snapRightHwnd != IntPtr.Zero || _tbSlideHwnd != IntPtr.Zero))
                        {
                            HideOverlayWindowsAtomic();
                        }
                        else if (comSwitched)
                        {
                            // Fast reveal: when COM switched, a 3-step alpha fade {180,90,0}
                            // with 10 ms steps uncovers the real desktop in ~30 ms instead of
                            // a frozen curtain. The SendInput fallback keeps the gentler fade.
                            byte[] fastSteps = new byte[] { 180, 90, 0 };
                            for (int i = 0; i < fastSteps.Length; i++)
                            {
                                DesktopSwitchNative.SetLayeredWindowAttributes(
                                    _hostHwnd, 0, fastSteps[i], DesktopSwitchNative.LWA_ALPHA);
                                Thread.Sleep(10);
                            }
                            if (_tbSlideHwnd != IntPtr.Zero)
                            {
                                DesktopSwitchNative.ShowWindow(_tbSlideHwnd, DesktopSwitchNative.SW_HIDE);
                            }
                        }
                        else
                        {
                            byte[] steps = new byte[] { 160, 64, 0 };
                            for (int i = 0; i < steps.Length; i++)
                            {
                                DesktopSwitchNative.SetLayeredWindowAttributes(
                                    _hostHwnd, 0, steps[i], DesktopSwitchNative.LWA_ALPHA);
                                DesktopSwitchNative.DwmFlush();
                            }
                            if (_tbSlideHwnd != IntPtr.Zero)
                            {
                                DesktopSwitchNative.ShowWindow(_tbSlideHwnd, DesktopSwitchNative.SW_HIDE);
                            }
                        }
                    }
                    else
                    {
                        if (_useDwm)
                        {
                            RenderDwmFrame(0.0);
                        }
                        else
                        {
                            RenderAtProgress(0.0);
                        }
                        DesktopSwitchNative.DwmFlush();
                        // Hide snapshot source forms behind opaque _hostForm before fading
                        // _hostForm so they can never show through the cancel reveal.
                        if (_snapLeftHwnd != IntPtr.Zero)
                        {
                            DesktopSwitchNative.ShowWindow(_snapLeftHwnd, DesktopSwitchNative.SW_HIDE);
                        }
                        if (_snapRightHwnd != IntPtr.Zero)
                        {
                            DesktopSwitchNative.ShowWindow(_snapRightHwnd, DesktopSwitchNative.SW_HIDE);
                        }
                        byte[] steps = new byte[] { 128, 0 };
                        for (int i = 0; i < steps.Length; i++)
                        {
                            DesktopSwitchNative.SetLayeredWindowAttributes(
                                _hostHwnd, 0, steps[i], DesktopSwitchNative.LWA_ALPHA);
                            DesktopSwitchNative.DwmFlush();
                        }
                        if (_tbSlideHwnd != IntPtr.Zero)
                        {
                            DesktopSwitchNative.ShowWindow(_tbSlideHwnd, DesktopSwitchNative.SW_HIDE);
                        }
                    }
                }
                catch (Exception ex)
                {
                    _owner.Log("DesktopSwitchOverlay: FinishClose error: " + ex.Message);
                }

                // Deferred snapshot: the reveal fade has completed and _curDc is still
                // alive and untouched (_leftDc / _rightDc are never read again), so cache
                // the departing desktop now (0 ms open cost, zero use-after-free) right
                // before teardown so a return switch reuses this exact bitmap. Only on a
                // real commit with a resolved key.
                if (!_useDwm && commitDir != 0 && _curDc != IntPtr.Zero && !string.IsNullOrEmpty(_desktopKey))
                {
                    IntPtr snapScreenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
                    if (snapScreenDc != IntPtr.Zero)
                    {
                        try
                        {
                            SlotSnapshot curCopy = CopyDc(snapScreenDc, _curDc, _bounds, _workBounds);
                            if (curCopy != null)
                            {
                                _owner.StoreSnapshot(_desktopKey, _desktopKey, curCopy);
                            }
                        }
                        finally
                        {
                            DesktopSwitchNative.ReleaseDC(IntPtr.Zero, snapScreenDc);
                        }
                    }
                }

                bool wasDwm = _useDwm;
                Rectangle postMon = _bounds;
                Rectangle postWork = _workBounds;
                TeardownVisuals();
                _owner.OnSessionClosed(this);
                if (wasDwm && !_owner._disposed)
                {
                    _owner.SchedulePostSwitchSnapshot(postMon, postWork);
                }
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

            private void HideOverlayWindowsAtomic()
            {
                int count = 0;
                if (_hostHwnd != IntPtr.Zero) count++;
                if (_snapLeftHwnd != IntPtr.Zero) count++;
                if (_snapRightHwnd != IntPtr.Zero) count++;
                if (_tbSlideHwnd != IntPtr.Zero) count++;
                if (count == 0) return;

                const uint hideFlags = DesktopSwitchNative.SWP_HIDEWINDOW
                    | DesktopSwitchNative.SWP_NOACTIVATE
                    | DesktopSwitchNative.SWP_NOMOVE
                    | DesktopSwitchNative.SWP_NOSIZE
                    | DesktopSwitchNative.SWP_NOZORDER;

                bool deferred = false;
                IntPtr hdwp = DesktopSwitchNative.BeginDeferWindowPos(count);
                if (hdwp != IntPtr.Zero)
                {
                    if (_hostHwnd != IntPtr.Zero && hdwp != IntPtr.Zero)
                    {
                        hdwp = DesktopSwitchNative.DeferWindowPos(
                            hdwp, _hostHwnd, IntPtr.Zero, 0, 0, 0, 0, hideFlags);
                    }
                    if (_snapLeftHwnd != IntPtr.Zero && hdwp != IntPtr.Zero)
                    {
                        hdwp = DesktopSwitchNative.DeferWindowPos(
                            hdwp, _snapLeftHwnd, IntPtr.Zero, 0, 0, 0, 0, hideFlags);
                    }
                    if (_snapRightHwnd != IntPtr.Zero && hdwp != IntPtr.Zero)
                    {
                        hdwp = DesktopSwitchNative.DeferWindowPos(
                            hdwp, _snapRightHwnd, IntPtr.Zero, 0, 0, 0, 0, hideFlags);
                    }
                    if (_tbSlideHwnd != IntPtr.Zero && hdwp != IntPtr.Zero)
                    {
                        hdwp = DesktopSwitchNative.DeferWindowPos(
                            hdwp, _tbSlideHwnd, IntPtr.Zero, 0, 0, 0, 0, hideFlags);
                    }
                    if (hdwp != IntPtr.Zero)
                    {
                        deferred = DesktopSwitchNative.EndDeferWindowPos(hdwp);
                    }
                }

                if (!deferred)
                {
                    if (_tbSlideHwnd != IntPtr.Zero)
                    {
                        DesktopSwitchNative.ShowWindow(_tbSlideHwnd, DesktopSwitchNative.SW_HIDE);
                    }
                    if (_snapLeftHwnd != IntPtr.Zero)
                    {
                        DesktopSwitchNative.ShowWindow(_snapLeftHwnd, DesktopSwitchNative.SW_HIDE);
                    }
                    if (_snapRightHwnd != IntPtr.Zero)
                    {
                        DesktopSwitchNative.ShowWindow(_snapRightHwnd, DesktopSwitchNative.SW_HIDE);
                    }
                    if (_hostHwnd != IntPtr.Zero)
                    {
                        DesktopSwitchNative.ShowWindow(_hostHwnd, DesktopSwitchNative.SW_HIDE);
                    }
                }
            }

            private void DisposeSnapshotForms()
            {
                if (_snapLeftForm != null)
                {
                    try { _snapLeftForm.ClearSource(); } catch { }
                    try { _snapLeftForm.Close(); } catch { }
                    try { _snapLeftForm.Dispose(); } catch { }
                    _snapLeftForm = null;
                }
                _snapLeftHwnd = IntPtr.Zero;

                if (_snapRightForm != null)
                {
                    try { _snapRightForm.ClearSource(); } catch { }
                    try { _snapRightForm.Close(); } catch { }
                    try { _snapRightForm.Dispose(); } catch { }
                    _snapRightForm = null;
                }
                _snapRightHwnd = IntPtr.Zero;
            }

            private void TeardownVisuals()
            {
                // Part 4: emit the per-session perf summary once, before releasing the
                // host, so every session logs exactly one perf line on close.
                if (!_perfLogged)
                {
                    _perfLogged = true;
                    try { LogPerfSummary(); } catch { }
                }

                // Atomically hide host + snapshot source forms + taskbar slide before
                // tearing down DWM thumbnails and closing windows so nothing flashes.
                HideOverlayWindowsAtomic();

                // Part 3: release every DWM thumbnail registered on the host HWND.
                UnregisterDwmThumbnails();
                DisposeSnapshotForms();
                DisposeTaskbarSlide();
                _wallpaperSrcHwnd = IntPtr.Zero;

                if (_hostForm != null)
                {
                    try { _hostForm.Close(); } catch { }
                    try { _hostForm.Dispose(); } catch { }
                    _hostForm = null;
                }
                _hostHwnd = IntPtr.Zero;

                // Only free DCs this Session actually owns. The pooled _curDc/_backDc
                // (when borrowed) and the borrowed _leftDc/_rightDc (owner wallpaper /
                // cached snapshot) are owned elsewhere and must not be touched here.
                if (_ownsCurDc)
                {
                    FreeDc(ref _curDc, ref _curBmp, ref _curOldBmp);
                }
                else
                {
                    _curDc = IntPtr.Zero;
                }
                if (_ownsBackDc)
                {
                    FreeDc(ref _backDc, ref _backBmp, ref _backOldBmp);
                }
                else
                {
                    _backDc = IntPtr.Zero;
                }
                _leftDc = IntPtr.Zero;
                _rightDc = IntPtr.Zero;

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
            public bool UseDwmDarkBg;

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
                // Painted directly via BitBlt or OnPaint; suppress default background erase.
            }

            protected override void OnPaint(PaintEventArgs e)
            {
                if (UseDwmDarkBg)
                {
                    e.Graphics.Clear(Color.FromArgb(0x0B, 0x0B, 0x0F));
                }
            }
        }

        // ---- Non-topmost, click-through backing window for cached DWM thumbnails ----

        private sealed class SnapshotSourceForm : Form
        {
            private IntPtr _srcDc;
            private int _srcX;
            private int _srcY;
            private int _srcW;
            private int _srcH;

            public SnapshotSourceForm()
            {
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                DoubleBuffered = false;
                SetStyle(ControlStyles.Opaque, true);
                SetStyle(ControlStyles.AllPaintingInWmPaint, true);
            }

            public void SetSource(IntPtr dc, int srcX, int srcY, int w, int h)
            {
                _srcDc = dc;
                _srcX = srcX;
                _srcY = srcY;
                _srcW = w;
                _srcH = h;
            }

            public void ClearSource()
            {
                _srcDc = IntPtr.Zero;
                _srcX = 0;
                _srcY = 0;
                _srcW = 0;
                _srcH = 0;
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
                    cp.ExStyle |= DesktopSwitchNative.WS_EX_TOOLWINDOW
                        | DesktopSwitchNative.WS_EX_NOACTIVATE
                        | DesktopSwitchNative.WS_EX_TRANSPARENT;
                    return cp;
                }
            }

            protected override void OnPaintBackground(PaintEventArgs e)
            {
                // Suppress default background erase to avoid any white flash.
            }

            protected override void OnPaint(PaintEventArgs e)
            {
                if (_srcDc != IntPtr.Zero && _srcW > 0 && _srcH > 0)
                {
                    IntPtr hdc = e.Graphics.GetHdc();
                    try
                    {
                        if (hdc != IntPtr.Zero)
                        {
                            DesktopSwitchNative.BitBlt(
                                hdc, 0, 0, _srcW, _srcH, _srcDc, _srcX, _srcY, DesktopSwitchNative.SRCCOPY);
                        }
                    }
                    finally
                    {
                        if (hdc != IntPtr.Zero)
                        {
                            e.Graphics.ReleaseHdc(hdc);
                        }
                    }
                    return;
                }
                e.Graphics.Clear(Color.FromArgb(0x0B, 0x0B, 0x0F));
            }
        }

        // ---- Topmost, non-activating, click-through sliding taskbar layered window ----

        private sealed class TaskbarSlideForm : Form
        {
            private readonly int _width;
            private readonly int _height;
            private IntPtr _hwnd;
            private IntPtr _memDc;
            private IntPtr _dib;
            private IntPtr _oldBmp;

            public TaskbarSlideForm(string appTitle, int width, int height)
            {
                Text = appTitle + " Desktop Switch Taskbar";
                _width = width;
                _height = height;
                FormBorderStyle = FormBorderStyle.None;
                ShowInTaskbar = false;
                StartPosition = FormStartPosition.Manual;
                AutoScaleMode = AutoScaleMode.None;
                DoubleBuffered = false;
                TopMost = true;
                SetStyle(ControlStyles.Opaque, true);
                SetStyle(ControlStyles.AllPaintingInWmPaint, true);
            }

            public bool InitResources()
            {
                if (_width < 1 || _height < 1)
                {
                    return false;
                }
                IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
                if (screenDc == IntPtr.Zero)
                {
                    return false;
                }
                try
                {
                    IntPtr ignoredBits;
                    if (!DesktopSwitchOverlay.CreateDib32TopDown(
                        screenDc, _width, _height, out _memDc, out _dib, out _oldBmp, out ignoredBits))
                    {
                        return false;
                    }
                    _hwnd = Handle;
                    return _hwnd != IntPtr.Zero;
                }
                finally
                {
                    DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
                }
            }

            public bool RenderSlide(
                IntPtr curDc,
                IntPtr leftDc,
                IntPtr rightDc,
                bool hasLeft,
                bool hasRight,
                int dstLeft,
                int dstTop,
                int offsetX,
                byte alpha)
            {
                if (_hwnd == IntPtr.Zero || _memDc == IntPtr.Zero || curDc == IntPtr.Zero)
                {
                    return false;
                }
                if ((offsetX < 0 && !hasRight) || (offsetX > 0 && !hasLeft))
                {
                    offsetX = 0;
                }
                int w = _width;
                int h = _height;

                if (offsetX == 0)
                {
                    DesktopSwitchNative.BitBlt(_memDc, 0, 0, w, h, curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                }
                else if (offsetX < 0)
                {
                    int split = w + offsetX;
                    if (split < 0) split = 0;
                    if (split > w) split = w;
                    if (split > 0)
                    {
                        DesktopSwitchNative.BitBlt(_memDc, 0, 0, split, h, curDc, -offsetX, 0, DesktopSwitchNative.SRCCOPY);
                    }
                    if (split < w)
                    {
                        int rem = w - split;
                        if (rightDc != IntPtr.Zero)
                        {
                            DesktopSwitchNative.BitBlt(_memDc, split, 0, rem, h, rightDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                        }
                        else if (hasRight)
                        {
                            DesktopSwitchNative.BitBlt(_memDc, split, 0, rem, h, curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                        }
                        else
                        {
                            DesktopSwitchNative.BitBlt(_memDc, split, 0, rem, h, curDc, split, 0, DesktopSwitchNative.SRCCOPY);
                        }
                    }
                }
                else
                {
                    int split = offsetX;
                    if (split < 0) split = 0;
                    if (split > w) split = w;
                    if (split > 0)
                    {
                        if (leftDc != IntPtr.Zero)
                        {
                            DesktopSwitchNative.BitBlt(_memDc, 0, 0, split, h, leftDc, w - split, 0, DesktopSwitchNative.SRCCOPY);
                        }
                        else if (hasLeft)
                        {
                            DesktopSwitchNative.BitBlt(_memDc, 0, 0, split, h, curDc, w - split, 0, DesktopSwitchNative.SRCCOPY);
                        }
                        else
                        {
                            DesktopSwitchNative.BitBlt(_memDc, 0, 0, split, h, curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                        }
                    }
                    if (split < w)
                    {
                        DesktopSwitchNative.BitBlt(_memDc, split, 0, w - split, h, curDc, 0, 0, DesktopSwitchNative.SRCCOPY);
                    }
                }

                IntPtr screenDc = DesktopSwitchNative.GetDC(IntPtr.Zero);
                if (screenDc == IntPtr.Zero)
                {
                    return false;
                }
                try
                {
                    DesktopSwitchNative.POINT dstPt;
                    dstPt.x = dstLeft;
                    dstPt.y = dstTop;
                    DesktopSwitchNative.SIZE sz;
                    sz.cx = w;
                    sz.cy = h;
                    DesktopSwitchNative.POINT srcPt;
                    srcPt.x = 0;
                    srcPt.y = 0;
                    DesktopSwitchNative.BLENDFUNCTION blend;
                    blend.BlendOp = DesktopSwitchNative.AC_SRC_OVER;
                    blend.BlendFlags = 0;
                    blend.SourceConstantAlpha = alpha;
                    blend.AlphaFormat = DesktopSwitchNative.AC_SRC_ALPHA;
                    return DesktopSwitchNative.UpdateLayeredWindow(
                        _hwnd,
                        screenDc,
                        ref dstPt,
                        ref sz,
                        _memDc,
                        ref srcPt,
                        0,
                        ref blend,
                        DesktopSwitchNative.ULW_ALPHA);
                }
                finally
                {
                    DesktopSwitchNative.ReleaseDC(IntPtr.Zero, screenDc);
                }
            }

            private void FreeResources()
            {
                if (_memDc != IntPtr.Zero)
                {
                    if (_oldBmp != IntPtr.Zero)
                    {
                        DesktopSwitchNative.SelectObject(_memDc, _oldBmp);
                        _oldBmp = IntPtr.Zero;
                    }
                    DesktopSwitchNative.DeleteDC(_memDc);
                    _memDc = IntPtr.Zero;
                }
                if (_dib != IntPtr.Zero)
                {
                    DesktopSwitchNative.DeleteObject(_dib);
                    _dib = IntPtr.Zero;
                }
                _hwnd = IntPtr.Zero;
            }

            protected override void Dispose(bool disposing)
            {
                FreeResources();
                base.Dispose(disposing);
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
                        | DesktopSwitchNative.WS_EX_TRANSPARENT
                        | DesktopSwitchNative.WS_EX_LAYERED;
                    return cp;
                }
            }

            protected override void OnPaintBackground(PaintEventArgs e)
            {
            }

            protected override void OnPaint(PaintEventArgs e)
            {
            }
        }

        // ---- Private P/Invokes (no coupling with ExposeOverlay internals) ----

        private static class DesktopSwitchNative
        {
            public const int WS_EX_TOOLWINDOW = 0x00000080;
            public const int WS_EX_TRANSPARENT = 0x00000020;
            public const int WS_EX_LAYERED = 0x00080000;
            public const int WS_EX_NOACTIVATE = 0x08000000;
            public const int WS_EX_TOPMOST = 0x00000008;

            public const uint LWA_ALPHA = 2;
            public const byte AC_SRC_OVER = 0x00;
            public const byte AC_SRC_ALPHA = 0x01;
            public const uint ULW_ALPHA = 0x00000002;
            public const uint BI_RGB = 0;
            public const uint DIB_RGB_COLORS = 0;
            public const int SW_HIDE = 0;
            public const int SW_SHOWNOACTIVATE = 4;

            public const uint SWP_NOSIZE = 0x0001;
            public const uint SWP_NOMOVE = 0x0002;
            public const uint SWP_NOZORDER = 0x0004;
            public const uint SWP_NOACTIVATE = 0x0010;
            public const uint SWP_SHOWWINDOW = 0x0040;
            public const uint SWP_HIDEWINDOW = 0x0080;
            public const int GWL_EXSTYLE = -20;
            public static readonly IntPtr HWND_TOPMOST = new IntPtr(-1);

            public const uint MONITOR_DEFAULTTONEAREST = 2;
            public const int MDT_EFFECTIVE_DPI = 0;

            public const int DWMWA_WINDOW_CORNER_PREFERENCE = 33;
            public const int DWMWCP_DONOTROUND = 1;

            public const int SRCCOPY = 0x00CC0020;
            public const int CAPTUREBLT = 0x40000000;

            public const uint SPI_GETDESKWALLPAPER = 0x0073;

            // ---- Part 3 (DWM thumbnail) + Part 2 (VBlank timing) constants ----
            public const int WS_EX_APPWINDOW = 0x00040000;
            public const int MinWindowSizePx = 50;

            public const int DWMWA_EXTENDED_FRAME_BOUNDS = 9;
            public const int DWMWA_CLOAKED = 14;

            public const int DWM_TNP_RECTDESTINATION = 0x00000001;
            public const int DWM_TNP_RECTSOURCE = 0x00000002;
            public const int DWM_TNP_OPACITY = 0x00000004;
            public const int DWM_TNP_VISIBLE = 0x00000008;
            public const int DWM_TNP_SOURCECLIENTAREAONLY = 0x00000010;

            [StructLayout(LayoutKind.Sequential)]
            public struct POINT
            {
                public int x;
                public int y;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct RECT
            {
                public int left;
                public int top;
                public int right;
                public int bottom;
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
                public uint biSize;
                public int biWidth;
                public int biHeight;
                public ushort biPlanes;
                public ushort biBitCount;
                public uint biCompression;
                public uint biSizeImage;
                public int biXPelsPerMeter;
                public int biYPelsPerMeter;
                public uint biClrUsed;
                public uint biClrImportant;
            }

            [StructLayout(LayoutKind.Sequential)]
            public struct BITMAPINFO
            {
                public BITMAPINFOHEADER bmiHeader;
                public uint bmiColors;
            }

            // dwmapi.h wraps DWM_THUMBNAIL_PROPERTIES in <pshpack1.h> (x64 = 45 bytes).
            // Layout borrowed verbatim from ExposeOverlay.cs ExposeNative.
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

            // DWM_TIMING_INFO (dwmapi.h, <pshpack1.h>, x64 = 292 bytes).
            // Verified field-for-field against Microsoft Learn ns-dwmapi-dwm_timing_info:
            // https://learn.microsoft.com/windows/win32/api/dwmapi/ns-dwmapi-dwm_timing_info
            // MS lists 40 logical members. DWM_FRAME_COUNT and QPC_TIME are both
            // ULONGLONG (8). The two UNSIGNED_RATIO members (rateRefresh, rateCompose)
            // are each two UINT32, split here into Numerator/Denominator -> 42 managed
            // members. cbSize and every cDX*/UINT field are UINT32 (4). Pack=1 removes
            // all padding so Marshal.SizeOf(typeof(DWM_TIMING_INFO)) == 292 and
            // cbSize is set to exactly that before each call.
            [StructLayout(LayoutKind.Sequential, Pack = 1)]
            public struct DWM_TIMING_INFO
            {
                public uint cbSize;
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

            // ---- SendInput keyboard chord (self-contained, matches WinMouseFix /
            // MacTrackpadFix layout: x64 INPUT = 40 bytes, KEYBDINPUT = 24 bytes). ----

            private const ushort VK_LCONTROL = 0xA2;
            private const ushort VK_LEFT = 0x25;
            private const ushort VK_RIGHT = 0x27;
            private const ushort VK_LWIN = 0x5B;

            private const uint INPUT_KEYBOARD = 1;
            private const uint KEYEVENTF_EXTENDEDKEY = 0x0001;
            private const uint KEYEVENTF_KEYUP = 0x0002;
            private const uint MAPVK_VK_TO_VSC = 0;

            private static readonly object SendLock = new object();
            private static readonly object ComLock = new object();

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

            [DllImport("user32.dll")]
            private static extern uint MapVirtualKey(uint uCode, uint uMapType);

            // Staged press/release of Win+Ctrl+Arrow. Windows 11 24H2/25H2 drops the
            // virtual-desktop chord when press and release arrive in one SendInput batch,
            // so press, pause, then release. Reports sent count, last error, and cbSize.
            public static bool SendSwitchDesktop(bool right, out uint sentTotal, out int lastErr, out int cbSize)
            {
                ushort arrow = right ? VK_RIGHT : VK_LEFT;
                cbSize = Marshal.SizeOf(typeof(INPUT));
                sentTotal = 0;
                lastErr = 0;

                lock (SendLock)
                {
                    uint sentDown = 0;
                    uint sentUp = 0;
                    try
                    {
                        INPUT[] down = new INPUT[3];
                        down[0] = MakeKeyInput(VK_LWIN, false);
                        down[1] = MakeKeyInput(VK_LCONTROL, false);
                        down[2] = MakeKeyInput(arrow, false);
                        sentDown = SendInput(3, down, cbSize);
                        sentTotal += sentDown;
                        if (sentDown < 3)
                        {
                            lastErr = Marshal.GetLastWin32Error();
                        }

                        Thread.Sleep(15);

                        INPUT[] up = new INPUT[3];
                        up[0] = MakeKeyInput(arrow, true);
                        up[1] = MakeKeyInput(VK_LCONTROL, true);
                        up[2] = MakeKeyInput(VK_LWIN, true);
                        sentUp = SendInput(3, up, cbSize);
                        sentTotal += sentUp;
                        if (sentUp < 3 && lastErr == 0)
                        {
                            lastErr = Marshal.GetLastWin32Error();
                        }
                    }
                    finally
                    {
                        // Only re-release when a press went down but the release batch did
                        // not fully land, so a partial press cannot stick. On the happy
                        // path (3 downs + 3 ups) this sends nothing, keeping the total at
                        // exactly 6 key events rather than 9.
                        if (sentDown > 0 && sentUp < 3)
                        {
                            try
                            {
                                INPUT[] release = new INPUT[3];
                                release[0] = MakeKeyInput(arrow, true);
                                release[1] = MakeKeyInput(VK_LCONTROL, true);
                                release[2] = MakeKeyInput(VK_LWIN, true);
                                SendInput(3, release, cbSize);
                            }
                            catch
                            {
                            }
                        }
                    }
                }

                return sentTotal == 6;
            }

            // ---- COM virtual-desktop switching (Windows 11 24H2 / 25H2) ----
            //
            // Vtable layout verified 1:1 against MScholtes/VirtualDesktop
            // VirtualDesktop11-24H2.cs (primary source). Only the minimal subset
            // needed to read the current desktop, walk to the adjacent desktop, and
            // switch is declared; every earlier vtable slot is preserved exactly so
            // no offset shift or marshaling mismatch is possible. On older Windows
            // (10 / 22H2 / 23H2) the IID differs, so the QueryService / cast throws
            // and TrySwitchDesktopCom cleanly reports comHandled=false for fallback.

            private static readonly Guid CLSID_ImmersiveShell =
                new Guid("C2F03A33-21F5-47FA-B4BB-156362A2F239");
            private static readonly Guid CLSID_VirtualDesktopManagerInternal =
                new Guid("C5E0CDCA-7B6E-41B2-9FC4-D93975CC467B");

            // TYPE_E_OUTOFBOUNDS: GetAdjacentDesktop returns this when already at the
            // leftmost / rightmost real OS desktop edge (no neighbour to move to).
            private const int TYPE_E_OUTOFBOUNDS = unchecked((int)0x80028CA1);
            private const int GET_ADJACENT_LEFT = 3;
            private const int GET_ADJACENT_RIGHT = 4;

            // IServiceProvider (6D5140C1-7436-11CE-8034-00AA006009FA). QueryService
            // returns the requested service interface as an IUnknown.
            [ComImport]
            [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
            [Guid("6D5140C1-7436-11CE-8034-00AA006009FA")]
            private interface IServiceProvider10
            {
                [return: MarshalAs(UnmanagedType.IUnknown)]
                object QueryService(ref Guid service, ref Guid riid);
            }

            // IVirtualDesktop (3F07F4BE-B107-441A-AF0F-39D82529072C). IsViewVisible is
            // kept as vtable slot 0 so GetId lands on slot 1 exactly as the primary
            // source defines it; its IApplicationView argument is marshaled as a raw
            // interface pointer (IntPtr) since it is never called here.
            [ComImport]
            [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
            [Guid("3F07F4BE-B107-441A-AF0F-39D82529072C")]
            private interface IVirtualDesktop
            {
                bool IsViewVisible(IntPtr view);
                Guid GetId();
            }

            // IVirtualDesktopManagerInternal (53F5CA0B-158F-4124-900C-057158060B27).
            // Slots from IUnknown offset 3, in exact source order:
            //   GetCount, MoveViewToDesktop, CanViewMoveDesktops, GetCurrentDesktop,
            //   GetDesktops, GetAdjacentDesktop, SwitchDesktop.
            // MoveViewToDesktop / GetDesktops arguments that are never called are
            // declared as IntPtr placeholders while keeping each slot's shape intact.
            [ComImport]
            [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
            [Guid("53F5CA0B-158F-4124-900C-057158060B27")]
            private interface IVirtualDesktopManagerInternal
            {
                int GetCount();
                void MoveViewToDesktop(IntPtr view, IVirtualDesktop desktop);
                bool CanViewMoveDesktops(IntPtr view);
                IVirtualDesktop GetCurrentDesktop();
                void GetDesktops(out IntPtr desktops);
                [PreserveSig]
                int GetAdjacentDesktop(IVirtualDesktop from, int direction, out IVirtualDesktop desktop);
                void SwitchDesktop(IVirtualDesktop desktop);
            }

            private static void SafeRelease(object obj)
            {
                if (obj != null && Marshal.IsComObject(obj))
                {
                    try { Marshal.ReleaseComObject(obj); }
                    catch { }
                }
            }

            // Primary desktop switch path. Returns true when it handled the request
            // (switched, or confirmed we are already at the real OS desktop edge).
            // Any error on older / future Windows builds with a different COM IID is
            // caught and reported via diag so the caller can fall back to SendInput.
            public static bool TrySwitchDesktopCom(bool right, out bool comHandled, out bool comSwitched, out bool atEdge, out string diag)
            {
                comHandled = false;
                comSwitched = false;
                atEdge = false;
                diag = "com-none";

                object shell = null;
                object mgrObj = null;
                IVirtualDesktop cur = null;
                IVirtualDesktop adj = null;
                lock (ComLock)
                {
                try
                {
                    Type shellType = Type.GetTypeFromCLSID(CLSID_ImmersiveShell);
                    if (shellType == null)
                    {
                        diag = "com-no-shell-type";
                        return false;
                    }
                    shell = Activator.CreateInstance(shellType);
                    IServiceProvider10 provider = shell as IServiceProvider10;
                    if (provider == null)
                    {
                        diag = "com-no-provider";
                        return false;
                    }

                    Guid service = CLSID_VirtualDesktopManagerInternal;
                    Guid iid = typeof(IVirtualDesktopManagerInternal).GUID;
                    mgrObj = provider.QueryService(ref service, ref iid);
                    IVirtualDesktopManagerInternal mgr = mgrObj as IVirtualDesktopManagerInternal;
                    if (mgr == null)
                    {
                        diag = "com-no-mgr";
                        return false;
                    }

                    cur = mgr.GetCurrentDesktop();
                    if (cur == null)
                    {
                        diag = "com-no-current";
                        return false;
                    }
                    Guid curId = cur.GetId();

                    int dir = right ? GET_ADJACENT_RIGHT : GET_ADJACENT_LEFT;
                    int hr = mgr.GetAdjacentDesktop(cur, dir, out adj);
                    if (hr == TYPE_E_OUTOFBOUNDS)
                    {
                        // Already at the leftmost / rightmost real OS desktop edge:
                        // handled cleanly, no SendInput fallback, no slot advance.
                        comHandled = true;
                        atEdge = true;
                        diag = "com-edge(0x80028CA1)";
                        return true;
                    }
                    if (hr != 0 || adj == null)
                    {
                        diag = "com-adj-hr:" + hr.ToString("X8", System.Globalization.CultureInfo.InvariantCulture);
                        return false;
                    }

                    Guid adjId = adj.GetId();
                    mgr.SwitchDesktop(adj);
                    comHandled = true;
                    comSwitched = true;
                    diag = "com-ok cur=" + curId.ToString("N") + "->adj=" + adjId.ToString("N");
                    return true;
                }
                catch (Exception ex)
                {
                    diag = "com-exc:" + ex.GetType().Name + ":"
                        + ex.HResult.ToString("X8", System.Globalization.CultureInfo.InvariantCulture);
                    return false;
                }
                finally
                {
                    if (adj != null && !object.ReferenceEquals(adj, cur)) SafeRelease(adj);
                    SafeRelease(cur);
                    if (mgrObj != null && !object.ReferenceEquals(mgrObj, shell)) SafeRelease(mgrObj);
                    SafeRelease(shell);
                }
                }
            }

            private static INPUT MakeKeyInput(ushort vk, bool keyUp)
            {
                INPUT inp = new INPUT();
                inp.type = INPUT_KEYBOARD;
                inp.u.ki.wVk = vk;
                inp.u.ki.wScan = (ushort)MapVirtualKey(vk, MAPVK_VK_TO_VSC);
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

            [DllImport("user32.dll")]
            public static extern bool SetLayeredWindowAttributes(IntPtr hwnd, uint crKey, byte bAlpha, uint dwFlags);

            [DllImport("user32.dll")]
            [return: MarshalAs(UnmanagedType.Bool)]
            public static extern bool GetLayeredWindowAttributes(IntPtr hwnd, out uint crKey, out byte bAlpha, out uint dwFlags);

            [DllImport("user32.dll")]
            public static extern bool ShowWindow(IntPtr hWnd, int nCmdShow);

            [DllImport("user32.dll")]
            public static extern bool SetWindowPos(IntPtr hWnd, IntPtr hWndInsertAfter, int X, int Y, int cx, int cy, uint uFlags);

            [DllImport("user32.dll")]
            public static extern bool UpdateWindow(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern IntPtr BeginDeferWindowPos(int nNumWindows);

            [DllImport("user32.dll")]
            public static extern IntPtr DeferWindowPos(IntPtr hWinPosInfo, IntPtr hWnd, IntPtr hWndInsertAfter, int x, int y, int cx, int cy, uint uFlags);

            [DllImport("user32.dll")]
            public static extern bool EndDeferWindowPos(IntPtr hWinPosInfo);

            [DllImport("user32.dll")]
            public static extern bool BringWindowToTop(IntPtr hWnd);

            [DllImport("user32.dll", EntryPoint = "GetWindowLongW")]
            public static extern int GetWindowLong(IntPtr hWnd, int nIndex);

            [DllImport("user32.dll")]
            public static extern IntPtr MonitorFromPoint(POINT pt, uint dwFlags);

            [DllImport("dwmapi.dll")]
            public static extern int DwmFlush();

            [DllImport("dwmapi.dll")]
            public static extern int DwmIsCompositionEnabled(out bool enabled);

            // ---- Part 2: VBlank composition timing ----
            [DllImport("dwmapi.dll")]
            public static extern int DwmGetCompositionTimingInfo(IntPtr hwnd, ref DWM_TIMING_INFO pTimingInfo);

            // ---- Part 3: DWM thumbnail composition (borrowed from ExposeOverlay) ----
            [DllImport("dwmapi.dll")]
            public static extern int DwmRegisterThumbnail(IntPtr dest, IntPtr src, out IntPtr thumb);

            [DllImport("dwmapi.dll")]
            public static extern int DwmUnregisterThumbnail(IntPtr thumb);

            [DllImport("dwmapi.dll")]
            public static extern int DwmUpdateThumbnailProperties(IntPtr thumb, ref DWM_THUMBNAIL_PROPERTIES props);

            [DllImport("dwmapi.dll")]
            public static extern int DwmQueryThumbnailSourceSize(IntPtr thumb, out SIZE size);

            [DllImport("dwmapi.dll", EntryPoint = "DwmGetWindowAttribute")]
            public static extern int DwmGetWindowAttributeInt(IntPtr hwnd, int attr, out int value, int size);

            [DllImport("dwmapi.dll", EntryPoint = "DwmGetWindowAttribute")]
            public static extern int DwmGetWindowAttributeRect(IntPtr hwnd, int attr, out RECT rect, int size);

            public delegate bool EnumWindowsProc(IntPtr hWnd, IntPtr lParam);

            [DllImport("user32.dll")]
            public static extern bool EnumWindows(EnumWindowsProc lpEnumFunc, IntPtr lParam);

            [DllImport("user32.dll")]
            public static extern bool IsWindow(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool IsWindowVisible(IntPtr hWnd);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern IntPtr SendMessageTimeout(IntPtr hWnd, uint msg, IntPtr wParam, IntPtr lParam, uint flags, uint timeoutMs, out IntPtr result);

            [DllImport("user32.dll")]
            public static extern bool IsIconic(IntPtr hWnd);

            [DllImport("user32.dll")]
            public static extern bool GetWindowRect(IntPtr hWnd, out RECT lpRect);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern int GetWindowTextLength(IntPtr hWnd);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern int GetClassName(IntPtr hWnd, System.Text.StringBuilder lpClassName, int nMaxCount);

            [DllImport("user32.dll")]
            public static extern uint GetDpiForWindow(IntPtr hWnd);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern IntPtr FindWindow(string lpClassName, string lpWindowName);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern IntPtr FindWindowEx(IntPtr hwndParent, IntPtr hwndChildAfter, string lpszClass, string lpszWindow);

            // MMCSS multimedia scheduling + high-resolution timer period. Used only to
            // keep the animation thread's wake granularity tight during a live swipe;
            // both are best-effort and always reverted in AnimLoop's finally block.
            [DllImport("avrt.dll", CharSet = CharSet.Unicode, SetLastError = true)]
            public static extern IntPtr AvSetMmThreadCharacteristicsW(
                [MarshalAs(UnmanagedType.LPWStr)] string taskName, ref uint taskIndex);

            [DllImport("avrt.dll", SetLastError = true)]
            public static extern bool AvRevertMmThreadCharacteristics(IntPtr avrtHandle);

            [DllImport("winmm.dll")]
            public static extern uint timeBeginPeriod(uint uPeriod);

            [DllImport("winmm.dll")]
            public static extern uint timeEndPeriod(uint uPeriod);

            [DllImport("dwmapi.dll", EntryPoint = "DwmSetWindowAttribute")]
            public static extern int DwmSetWindowAttributeInt(IntPtr hwnd, int attr, ref int value, int size);

            [DllImport("shcore.dll")]
            public static extern int GetDpiForMonitor(IntPtr hmonitor, int dpiType, out uint dpiX, out uint dpiY);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateCompatibleDC(IntPtr hdc);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateCompatibleBitmap(IntPtr hdc, int cx, int cy);

            [DllImport("gdi32.dll", SetLastError = true)]
            public static extern IntPtr CreateDIBSection(
                IntPtr hdc,
                ref BITMAPINFO pbmi,
                uint usage,
                out IntPtr ppvBits,
                IntPtr hSection,
                uint offset);

            [DllImport("gdi32.dll")]
            [return: MarshalAs(UnmanagedType.Bool)]
            public static extern bool GdiFlush();

            [DllImport("gdi32.dll")]
            public static extern IntPtr SelectObject(IntPtr hdc, IntPtr h);

            [DllImport("gdi32.dll")]
            public static extern bool DeleteDC(IntPtr hdc);

            [DllImport("gdi32.dll")]
            public static extern bool DeleteObject(IntPtr ho);

            [DllImport("gdi32.dll")]
            public static extern bool BitBlt(IntPtr hdcDest, int xDest, int yDest, int wDest, int hDest,
                IntPtr hdcSrc, int xSrc, int ySrc, int rop);

            [DllImport("gdi32.dll")]
            public static extern IntPtr CreateSolidBrush(int crColor);

            [DllImport("user32.dll")]
            public static extern int FillRect(IntPtr hDC, ref RECT lprc, IntPtr hbr);

            [DllImport("user32.dll", CharSet = CharSet.Unicode)]
            public static extern bool SystemParametersInfo(uint uiAction, uint uiParam, System.Text.StringBuilder pvParam, uint fWinIni);
        }
    }
}
