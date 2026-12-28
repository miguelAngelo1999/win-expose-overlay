# win-expose-overlay

Shared, driverless macOS-style overlays for Windows 10/11, written in pure C# 5.0
against `.NET Framework 4.x` (`csc.exe`, no NuGet, no `/unsafe`). Used by both
**WinMouseFix** and **WinTrackpadFix**.

Two components:

- **`ExposeOverlay`** - 1:1 continuous Mission Control and App Expose. Composites
  live DWM thumbnails above a crisp, full-brightness wallpaper backdrop, preserves
  the real Windows 11 taskbar Acrylic blur via a BitBlt curtain, and settles with a
  critically damped spring.
- **`DesktopSwitchOverlay`** - 1:1 continuous horizontal virtual-desktop switching.
  Slides GDI BitBlt snapshots of the neighbouring desktops behind an opaque curtain
  so Windows' native switch animation never flashes through. Reads the virtual
  desktop GUIDs from the registry (`Microsoft.Win32`, read-only) to key desktop
  snapshots stably, rubberband-resist drags toward a non-existent edge, and poll for
  the real desktop switch before advancing its slot counter.

Both run on a dedicated STA UI thread with a lock-free `Interlocked` drive path, so
the input parser thread never blocks.

## Dependencies

None beyond the Base Class Library, WinForms, and GDI+. No NuGet packages, no
unsafe code. Compiles clean at `csc.exe /warn:4`.

## Public API

### `ExposeOverlay`

```csharp
public ExposeOverlay(Action<string> log);                      // appTitle defaults to "WinExposeOverlay"
public ExposeOverlay(Action<string> log, string appTitle);     // parameterize window + thread names

public bool SmoothOpenSlewClamp { get; set; }                  // default false

public bool IsOpen { get; }
public bool IsAppOnly { get; }

public bool BeginDrag(bool appOnly, bool darkMode);
public void Drive(double progress01);
public void EndDrag(double velocityProgressPerSec);
public void EndDrag(double velocityProgressPerSec, bool isClosingDrag);
public void Toggle(bool appOnly, bool darkMode);
public void Dismiss();
public void Dispose();
```

### `DesktopSwitchOverlay`

```csharp
public DesktopSwitchOverlay(Action<string> log);               // appTitle defaults to "WinExposeOverlay"
public DesktopSwitchOverlay(Action<string> log, string appTitle);

public bool IsOpen { get; }
public bool BeginDrag();                // start a desktop-switch drag session
public void Drive(double progressSigned); // 1:1 signed drag progress (negative = left)
public void EndDrag(double velocityProgressPerSec); // release -> spring-settle & commit
public void Cancel();                   // abort the in-flight drag
public void Dispose();                  // tear down the overlay
```

### `appTitle`

Sets the on-screen window titles (for example `"WinMouseFix Mission Control"`) and
the worker thread names (`"WinMouseFixExposeOverlay"`, `"WinMouseFixExposeAnim"`,
`"WinMouseFixExposeIcons"`, `"WinMouseFixDesktopSwitchOverlay"`,
`"WinMouseFixDesktopSwitchAnim"`). An empty or null value falls back to
`"WinExposeOverlay"`.

### `SmoothOpenSlewClamp`

Controls the animation loop's per-frame slew ceiling:

- **`false` (default)** - 1:1 trackpad scrubbing. Progress tracks the finger with
  only light exponential smoothing; the single-frame integration dt is capped at
  50 ms. Use this for trackpad-driven hosts (WinTrackpadFix).
- **`true`** - mouse-driven hosts (WinMouseFix). The integration dt is capped at
  18 ms (~1 VSync) and each frame's progress change is capped at
  `max(0.055, rawDt * 6.5)`, so a fast mouse-button or wheel trigger animates
  smoothly over ~10-12 compositor frames with no frame-skipping.

## Windows 11 Acrylic preservation

`DwmRegisterThumbnail` on `Shell_TrayWnd` strips the taskbar's Acrylic blur. To keep
it, `ExposeOverlay` BitBlts the live composited taskbar strip before the host is
shown (`TryCaptureTaskbarCurtain`) and fades a tiny borderless layered curtain window
(`TbCurtainForm` / `PaintTbCurtain`) instead of a blur-less DWM thumbnail. The
wallpaper backdrop is drawn crisp and unblurred at full brightness with
`HighQualityBicubic` scaling.

## Using as a git subtree

Add the shared library to a consuming repo (WinMouseFix or WinTrackpadFix):

```sh
git subtree add --prefix=shared/win-expose-overlay \
  https://github.com/miguelAngelo1999/win-expose-overlay.git main --squash
```

Pull later updates:

```sh
git subtree pull --prefix=shared/win-expose-overlay \
  https://github.com/miguelAngelo1999/win-expose-overlay.git main --squash
```

Then compile both `shared/win-expose-overlay/ExposeOverlay.cs` and
`shared/win-expose-overlay/DesktopSwitchOverlay.cs` into the host assembly, add
`using WinExposeOverlay;`, and construct with your app title:

```csharp
ExposeOverlay expose = new ExposeOverlay(Log, "WinMouseFix");
expose.SmoothOpenSlewClamp = true;   // mouse-driven host
```

## License

MIT. See [LICENSE](LICENSE).
