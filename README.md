# WeilExplicitFormula

Montgomery–Vaughan Theorem 12.13 (Weil's explicit formula, q = 1) and what it needs beyond the
Riemann–Stieltjes library `Garald1/RiemannStieltjes`: the digamma function (Theorem C.5,
Lemma 12.14), the Fourier integral theorem for L¹ ∩ BV(ℝ), and the analysis of ζ. Lean and Mathlib
pinned as in IEANTN. See `PORTING.md` and `STATUS.md`.

    lake exe cache get && lake build

## Branch `mertens-note`

The library `MertensNote` (not in the default targets) has the Lean statements for formalizing
*Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude, 27 November 2026):
Theorem 1.1, the classical inputs, and the note's numbered results, and their proofs; also
Theorem 1.2, the bound under QRH(7/8) (`MertensNote/QRH/`). See `MertensNote/BLUEPRINT.md`.
Build it with `lake build MertensNote`; the kernel checks of the numerics take many hours (those
for Theorem 1.2 alone about 18 core-hours).
