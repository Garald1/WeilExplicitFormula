# Comparator timings, 5–6 December 2026 (step 1 of HANDOVER.md)

Machine: 2 vCPU, 7.7 GB RAM, but shell processes capped at 6 GiB by a memory cgroup; Landlock ABI 7.
Tooling at IEANTN's pins (`scripts/verify-comparator.sh`): Comparator `10dd2b33`, lean4export `cacf989b`,
NanoDa `68d5ca9d`, landrun `811cfff5`. Lean `v4.34.0-rc2` was installed from GitHub's release asset
(`release.lean-lang.org` is blocked here). landrun was built from source: its Go dependencies were
fetched from GitHub (`proxy.golang.org` and `kernel.org` are blocked), x/sys was checked against
landrun's `go.sum` (hash matches), and libcap's `psx` was replaced by a stub forwarding to
`syscall.AllThreadsSyscall` (what psx does without cgo). That is fine for timing, but it is **not** the
trusted base of a receipt.

## 1. One QRH data module: `Data/S/P0_27`

Challenge `s0_27.check = true` (sorry), solution `s0_27_ok`; full Comparator run, NanoDa enabled: **accepted**.

| phase | time | peak memory |
|---|---|---|
| build of the module (elaboration, kernel included) | 451 s | 4.48 GiB |
| Comparator total (build cached, both exports, both kernels) | 571 s | 3.63 GiB |
| NanoDa alone on the same export (2 threads) | 86 s wall, 162 s CPU | 1.81 GiB |
| Lean kernel replay (571 − 30 − 86) | ≈ 455 s, one thread | |

## 2. Theorem 1.1: `theorem_1_1_of` and `proposition_4_3_of`, from E1–E3

- Build of the whole closure: **4.44 core-hours** of elaboration (453 modules; the handover said
  about 3), 2.3 h wall on 2 cores, peak 5.62 GiB. ModelLData alone: 1.70 h (MM08 31 min, M13 18 min).
- Export of the solution closure: 751 MB, 14.1 M lines, 57 s, lean4export peak 4.4 GiB.
- Comparator itself could not finish here: NanoDa (4 threads) was killed at 3.7 GB while Comparator
  held 2.3 GB; Comparator's own Lean replay then grew to 6.1 GB and was killed 61 min into the replay.
- **Lean kernel replay of the closure, measured separately** (fresh kernel environment, constants
  read from the compiled files, module by module): **3.62 h on one thread**, peak 5.69 GiB, accepted.
  Mathlib and core libraries: 0.024 h. The analytic part (WeilExplicitFormula, RiemannStieltjes,
  non-numeric MertensNote): about 0.05 h. Everything else is the numerics: each data module replays in
  0.8–1.0 times its build time (MM08 1675 s vs 1855 s; M13 1070 s vs 1109 s).
- NanoDa on the whole export: with 4 threads it reached 6.2 GB while parsing and was killed (6 GiB cap);
  with 1 thread it got past a parse peak of about 5.9 GB but was then killed with 17 min done, by my
  error of running it beside the replay. No full time.

Replay cost per piece (Lean kernel, one thread, this CPU), from the closure of each theorem:

| piece | replay | build (core-h) | of which only this piece |
|---|---|---|---|
| `theorem_1_1_low_of` (x ≤ 10^219) | 1.26 h | 1.69 | 1.18 h |
| `mertens_set_6_of` | 0.52 h | 0.72 | 0.42 h |
| `mertens_sets_7_8_of` | 1.04 h | 1.32 | 0.94 h |
| `mertens_sets_9_14_of` | 1.04 h | 1.31 | 0.97 h |
| `proposition_4_3_of` | 0.07 h | 0.17 | 0.00 h |
| whole of `theorem_1_1_of` | 3.62 h | 4.34 | |

NanoDa on the `mertens_set_6_of` closure alone (615 MB export): **accepted, 2306 s on one thread**,
peak 5.85 GiB, against 1870 s of Lean replay for the same piece (ratio 1.18; it was 0.36 for
`S/P0_27`).

## 3. What a node costs

Comparator = build of the closure (in parallel, but memory-limited: data modules need 4.5–6.2 GB each)
+ Lean replay (one thread, about the kernel time of the closure) + NanoDa (between 0.4 and 1.2 times the
Lean replay in CPU, spread over up to 4 threads) + fixed costs (Mathlib cache, core build, exports:
about 0.3 h). At this machine's speed, with R the Lean replay time of the node: roughly 1.5R to 1.9R
plus 0.3 h. GitHub's `ubuntu-latest` (4 vCPU, 16 GB) may be faster or slower per core; the first real
run will tell.

- Theorem 1.1 as one node: R = 3.6 h, so about 6–7 h. It does not fit in 360 minutes.
- To keep each node near 4 h with margin: **R ≤ 2 h per node**.
- Memory: NanoDa peaks near 6 GB, and Comparator holds 2–3 GB of exports while it runs, then grows
  during its own replay (above 6.1 GB for the whole of Theorem 1.1). 16 GB should hold one node of
  the size above, but not two data modules building beside NanoDa.
