# Wrela visual language and WebGPU scanout design

This document explains how Wrela builds interactive web and desktop interfaces without HTML authoring, CSS stylesheets, React, or third-party JavaScript frameworks. Instead of introducing a separate styling language or expanding `WrelaCore`, Wrela layers a small Tier 2A declarative visual syntax (`view` and typed `Theme` structs) over `stdlib/ui.wrela`, compiles UI logic and layout into 6-kernel-verified `wasm_simd128` binaries, and paints flat draw commands through a minimal WebGPU scanout shell.

## Architecture overview

One `.wrela` codebase owns both backend state machines and interactive UI state machines. Tier 2A `wrela expand` desugars `view` syntax into `WrelaCore`'s bounded inductive `enum Widget` type and terminating `fold` layout engine, emitting a flat binary `DrawCmd` buffer in linear memory (`MemProfile.bulk`) shared across browsers, desktop nodes, and headless verification.

```mermaid
flowchart TD
	V["Tier 2A view syntax, Theme structs, and visual invariants"]
	E["wrela expand to WrelaCore enum Widget and fold layout"]
	B["6-kernel verified binary (wasm_simd128, x86_64_v2, or arm64_v82)"]
	D["Zero-copy flat DrawCmd buffer in linear memory"]
	S1["Browser scanout (~500 to 1,000 LOC WebGPU, Canvas2D fallback)"]
	S2["Desktop and edge scanout (wrela-guid on wgpu, Vulkan, Metal, DRM)"]
	S3["Headless CI, wrela dst, and wrela-shadowd (DrawCmd and PPM hash diffs)"]

	V --> E
	E --> B
	B --> D
	D --> S1
	D --> S2
	D --> S3
```

Because `view`, `Theme`, and `stdlib/ui.wrela` expand strictly before proof admission, this entire visual layer adds 0 lines to `WrelaCore` and leaves `core_kernel_id` unchanged.

## Declarative `view` syntax and typed design tokens

A Wrela `view` is a pure function mapping application state and a typed `Theme` struct to a bounded inductive `Widget` tree. There is no mutable DOM, no global CSS cascade, no class-name collision, and no floating-point `NaN`. All geometry, spacing, and color math use exact integer and fixed-point units (`MilliPx`, `U32`, and `Rat`), guaranteeing bit-identical layout on every GPU, operating system, and `wrela dst` run.

```wrela
	use stdlib ui

	view CheckoutCard(state: CheckoutState, theme: Theme) -> Widget {
		column(gap = theme.space.md, pad = theme.space.lg, fill = theme.bg.card, radius = 12, shadow = theme.elev.md) {
			text(state.title, font = theme.type.heading, color = theme.fg.primary)
			text(state.subtitle, font = theme.type.body, color = theme.fg.muted)

			row(gap = theme.space.sm, align = Center, justify = SpaceBetween) {
				text(format_money(state.total_cents), font = theme.type.mono, color = theme.fg.primary)
				button("Pay now", id = PayBtn, enabled = state.can_pay, fill = theme.accent, min_h = 44)
			}
		}
	}
```

Light mode, dark mode, high-contrast palettes, and compact mobile spacing are plain `Theme` values passed explicitly into `view` functions rather than ambient mutable styles.

## Mathematical visual invariants

Traditional UI frameworks evaluate layout imperatively and rely on manual browser resizing to catch clipped controls, overlapping popups, or illegible dark-mode text. Wrela attaches declarative visual invariants directly to `view` outputs so `wrela probe`, `wrela dst`, and 6-kernel proofs check every screen size and state automatically.

```wrela
	inv visual_safety(state: CheckoutState, theme: Theme, vp: Viewport)
		where vp.w in 320..3840 && vp.h in 480..2160
	{
		let laid = layout(CheckoutCard(state, theme), vp)

		// No widget clips or escapes the viewport at any supported resolution
		forall w in nodes(laid): inside(w.rect, vp)

		// Interactive hitboxes never overlap (a toast or badge cannot cover PayBtn)
		forall a, b in hitboxes(laid): a.id != b.id => disjoint(a.rect, b.rect)

		// Minimum mobile touch target size enforced across all states
		forall b in hitboxes(laid): b.rect.w >= 44 && b.rect.h >= 44

		// Exact rational WCAG AA contrast ratio (>= 4.5 to 1) across every theme
		forall t in text_nodes(laid): contrast_ratio(t.fg, t.bg) >= 45 / 10
	}
```

Secret isolation extends directly to rendered pixels. Because `sec` fields obey `DeclassifyingNI`, password and API key widgets can only emit masked bullet glyphs into `DrawCmd`. A UI typo cannot render raw secret bytes onto a canvas, screenshot log, or shadow trace.

## Deterministic animations and flat `DrawCmd` ABI

Animations avoid uncontrolled browser timer callbacks. An active transition stores `(from_val, to_val, start_ms, duration_ms)` inside application state and evaluates exact rational easing curves (such as `ease_out_cubic`) against monotonic `stdlib/time.wrela` ticks. Every animation frame is deterministic, scrubbable, and reproducible inside `wrela dst` and `wrela obs`.

The verified layout `fold` writes a compact binary command list into `MemProfile.bulk` linear memory. Twelve GPU draw operations cover virtually all modern application interfaces:

- **`Box`.** A single signed-distance-field (SDF) WGSL shader renders solid fills, linear gradients, rounded corners, crisp borders, and soft drop shadows at 120 FPS.
- **Geometric shapes (`Circle`, `Line`, `Path`).** Renders icons, charts, dividers, and line illustrations.
- **`GlyphRun`.** Draws shaped text quads sampled from the native glyph texture atlas.
- **`ImageQuad`.** Draws decoded textures, avatars, and uploaded media.
- **State stack (`ClipPush`, `ClipPop`, `TransformPush`, `TransformPop`, `OpacityPush`, `OpacityPop`).** Handles scroll clipping, nested transforms, and fade transitions cleanly.
- **`CustomViewport(id, uniform_bytes)`.** Bounded escape hatch for specialized 3D scenes or custom WebGPU shaders without modifying `WrelaCore` or `stdlib/ui.wrela`.

## Minimal browser scanout shell and three native bridges

The untrusted browser shell stays around 500 to 1,000 LOC of zero-dependency JavaScript and WGSL. It uploads the `DrawCmd` buffer from `.wasm` linear memory directly to WebGPU, forwards pointer, keyboard, resize, and animation events back into the `.wasm` step function, and sends binary RPC frames to Cloudflare Workers or `wrela-serve-core`.

To match native browser ergonomics without importing frontend frameworks, the shell includes three small built-in bridges:

1. **Text shaping, mobile keyboards, IME, clipboard, and Passkey autofill.** The shell rasterizes Unicode glyphs and emoji on demand using browser `OffscreenCanvas` into a WebGPU texture atlas, and syncs one hidden native `<input>` element whenever a `.wrela` text field gains focus so touch keyboards, IME composition, copy and paste, and password managers work natively.
2. **Accessibility and search indexing.** The shell projects a lightweight invisible ARIA mirror tree (`button`, `link`, `heading`, labels, and routes) directly from the verified `enum Widget` tree for screen readers. For public marketing or documentation routes, a Cloudflare Worker renders a static HTML snapshot directly from the same verified `.wasm` widget tree while interactive sessions run WebGPU.
3. **Automatic graphics fallback.** Because the verified `.wasm` module emits abstract `DrawCmd` records rather than raw GPU calls, the shell defaults to WebGPU and falls back automatically to WebGL2 or Canvas2D on older devices with zero changes to the application binary.

## Development workflow with empirical inspection, DST, and shadow mode

Visual aesthetics stay empirical while structural safety stays mathematical:

- **Fast visual iteration (`wrela dev`).** Developers run unverified Draft Mode with under 50 ms hot reload directly into the live WebGPU browser canvas, inspecting spacing, colors, motion, and feel directly while strictly blocking Draft builds from `.cas/` and production.
- **Deterministic UI plus backend simulation (`wrela dst`).** Before shipping, `wrela dst` replays tens of thousands of simulated click, typing, viewport-resize, and network-partition sequences against the exact `.wasm` binary, checking visual invariants and recording deterministic `DrawCmd` and PPM frame digests.
- **Live visual shadow testing (`wrela-shadowd`).** Production deployments mirror real user input streams onto candidate `.wasm` builds and compare emitted `DrawCmd` hashes before flipping the signed deployment hash.
- **Fast collaboration with AI coding agents.** Humans steer taste visually ("give the header more breathing room, lighten the card shadow"), while agents edit a compact typed `view` and `Theme` grammar where visual invariants mechanically prevent contrast regressions, mobile overflow, hitbox collisions, or secret leaks.

## Relationship to active and planned roadmaps

This design builds directly on capabilities already scoped across the active plans with zero changes to `WrelaCore`:

- [PRODUCTION_EXPANSION_PLAN.md](file:///home/ryanwible/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/cf975b24-702b-4b74-b73c-dbf377726ed3/PRODUCTION_EXPANSION_PLAN.md) lands `wrela expand` (`EXP-1B`), bounded inductive `enum` plus structural `fold` (`EXP-2A`), `WrelaTargets.Isa.Wasm` and `WrelaIRToWasm` (`EXP-1E`, `EXP-3D`), and the initial `reactive_ui_machine.wrela`, `stdlib/ui_widgets.wrela`, and desktop `wrela-guid` sidecar (`EXP-3C`).
- [WRELA_HUB_PLAN.md](file:///home/ryanwible/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/cf975b24-702b-4b74-b73c-dbf377726ed3/WRELA_HUB_PLAN.md) deploys verified `.wasm` backends onto Cloudflare Workers, Durable Objects, and R2 (`HUB-3D`), giving full-stack `.wrela` web apps a single global edge hosting target.
- [WRELA_VERTICAL_VISION.md](file:///home/ryanwible/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/cf975b24-702b-4b74-b73c-dbf377726ed3/WRELA_VERTICAL_VISION.md) situates this Tier 2A visual and full-stack layer inside the overall five-stage roadmap and long-horizon frontier.
