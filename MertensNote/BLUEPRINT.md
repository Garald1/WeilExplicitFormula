# Blueprint: formalizing the Mertens note

*Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude). Written for the
version of 27 November 2026 (18 pages; the PDF Harald attached on 30 November), and updated for that
of 1 December 2026 (22 pages), whose Theorem 1.1 starts at `x = 10^12`. This file maps every step of
the note to what it needs and to where it stands. Numbering is the note's.

Legend: **I** = an IEANTN node (statement in IEANTN); **L** = proved in Lean (in the library or a
package); **C** = a classical input, stated in `MertensNote/Inputs.lean` (A1–C2 proved by the library
chat, `MertensNote/TASK_classical_inputs.md`, and ported in `MertensNote/Classical/`; D1–D2 ported
in `MertensNote/Hilbert/`); **N** = the note's own argument, to be formalized here;
**#** = numerics.

## 0. The target, and the shape in IEANTN

`MertensNote/Statement.lean` (compiled at IEANTN's versions, Lean `v4.34.0-rc2`, Mathlib `71a80585`)
states Theorem 1.1 as two propositions: `theorem_1_1` (1.4), with the six values of `c` (`0.93` for
`x ≥ 10^12`, then `0.85`, `0.8`, `0.7`, `0.6`, `0.5` from `10^16`, `10^19`, `10^28`, `10^42`,
`10^73`), and `theorem_1_1_tail` (1.5). Both have RH (Mathlib's `RiemannHypothesis`) as hypothesis. `mertens x` is
`∑_{1 ≤ n ≤ ⌊x⌋} μ(n)`; in IEANTN it would be a new Vocabulary definition.

`MertensNote/Results.lean` states, the same way, the numbered results of §§2–4 that do not involve
the random model of §3:
- Lemma 2.1, identity (2.4), Proposition 2.2, the closed forms of `J₀`, `J₁` (`weightJ_closed`),
  Lemmas 2.4 and 2.5;
- Lemmas 3.1, 3.4 (ii) and 3.4 (iii);
- the counting fact in the proof of Lemma 4.1, Lemma 4.1 itself, and Lemma 4.2.

Departures from the note, each noted in its docstring:
- Lemma 2.5 excludes `s = 1`, where Lean's `riemannZeta 1` is a junk value.
- Lemma 3.4 (iii) asks only that `f` be non-increasing; the note also asks continuity and piecewise
  `C¹`. The statement is therefore more general than the note's; the proof (a summation by parts
  over the integers) does not need the extra hypotheses.

**Correction (30 November).** The first version of Lemma 3.4 (iii) was misparsed. In Lean,
`∫ y in Y..N, f y + c` is the integral of `f y + c`: the integral's body extends over `+` and `-`
(a sum's body does not). The statement written as `c₀ * ∫ y in Y..N, f y + (c₀Y - ψ(Y)) f(Y)` thus
said something other than the note. The integrals are now in parentheses. All the other integrals in
`Statement.lean`, `Results.lean` and `Inputs.lean` were checked for the same problem; none has it.

`MertensNote/Model.lean` defines the random model of §3 and states Lemma 3.2, Proposition 3.3 and
Lemma 3.4 (i) (see §2 below).

Still to be stated: the certificate (§4). (4.2) and Lemma 4.4 are stated in `Model.lean` (4.4 below).

Each statement was checked numerically (mpmath):
- Lemma 2.1 at sample `a`, `N`, `n`;
- (2.4) with 600 zeros, to `4·10^{-8}` after the tail;
- Proposition 2.2 at three values of `t`;
- Lemma 2.4 on a grid;
- Lemma 3.1 on 20 000 random cases;
- Lemma 3.4 (ii) and Lemma 4.2 at sample points;
- the counting fact, exhaustively modulo 36.

These checks test the mathematics, not Lean's reading of the statement, so they cannot catch a
misparse like the one above. Proving the statement in Lean is the check that does.

Proposed layout (to be agreed with Harald, and then with Tao):

- **A node for the note** (family name to be decided), with conclusions `theorem_1_1` and
  `theorem_1_1_tail`. It imports:

  | Input | Used in | Status |
  |---|---|---|
  | `WeilExplicitFormula.v1` (MV Theorem 12.13, `q = 1`) | (2.6) (**L** here from it, (2.4), A1, A2, B1) | **I**, #290; **L** (library), solution checked locally by Comparator; copied as `Inputs.WeilExplicitFormula` (E3) |
  | `ZetaHadamard.v1` (partial fractions of `ζ'/ζ`) | (2.4) (**L** here from it and C1) | **I**; **L** in the library (881c09b0, 28 Nov), not yet ported (Task 8); copied as `Inputs.ZetaPartialFractions` |
  | `RosserSchoenfeld1962.v1` (`ψ(y) < 1.03883 y`) | Lemmas 3.4(iii), 4.2 (both **L** here from it) | **I**, **L**, verified; copied as `Inputs.PsiBoundRS62` |
  | new: the numerics of §4.2 (the small certificate) | Theorem 1.1, `10^12 ≤ x ≤ exp(10^40)` | to state; to be proved in Lean (§4 below) |

  Two inputs of the earlier plan are no longer needed. `LowZeroes.v1` (no zeros below
  `14.1347…`) was for Lemma 2.5, which is now proved in Lean without any information on the zeros
  (2.10). A new node for `|M(x)| ≤ √x` with `x ≤ 10^16` [Hur18; CH25, Lemma 6.7] was for the range
  below `10^16`; since 1 December Theorem 1.1 starts at `10^12`, and `[10^12, 10^16]` is covered by
  the small certificate.

- The classical inputs are used inside the solution. A1–C2 are **L**: proved by the library chat and
  ported in `MertensNote/Classical/` (standard axioms only); `MertensNote/Discharge.lean` combines
  them with the proofs that took them as hypotheses (`lemma_2_1_holds`, `lemma_2_4_holds`,
  `lemma_3_4_i_holds`, `identity_2_4_of`, `ineq_2_6_of`, `proposition_2_2_of`,
  `proposition_3_3_of`, `lemma_4_1_of`), and with Lemma 2.5 (`lemma_2_5_holds`).
  D1–D2 (Montgomery–Vaughan) come from `calr3/ternary-goldbach` (Apache 2.0):
  `Prelim/HilbertReal.lean` proves the weighted Hilbert inequality with 4.66 in place of 3π/2,
  following Yangjit (arXiv:2203.14950). It is ported in `MertensNote/Hilbert/` (it built at IEANTN's
  versions with no changes beyond import paths), and `MertensNote/Hilbert/MV.lean` proves D1 and D2
  from it: **L**, standard axioms only. MV74 could also become a standard node of its own; that is
  for later.

## 1. Section 2: the pointwise bound

Notation: `P_a(x) = a/(a² + x²)`; `F̂(ξ) = ∫ F(x) e^{-2πixξ} dx`.

**2.1 Lemma 2.1** (CCM19, Lemma 9). `M_a = M_{a,N}` is entire, `M_a ≥ P_a` on `ℝ`,
`(1/π) M̂_a(log n/2π) = (n^{-a} - n^a N^{-2a})/(1 - N^{-a})²` for `1 ≤ n ≤ N` and `0` for `n ≥ N`;
`∫(M_a - P_a) = 2πN^{-a}/(1 - N^{-a})`. **L** (`proof_lemma_2_1` in
`MertensNote/Proofs/Majorant.lean`), from **C**-B1 taken as a hypothesis.
- Entire: the second factor vanishes at `z = ±ia` (removable singularities). In Lean, stated as
  "there is an entire function equal to the formula wherever `a² + z² ≠ 0`". The function is
  `(a/sinh²(aL/2)) S(z - ia) S(z + ia)` with `S = dslope (w ↦ sin(wL/2)) 0`, entire by Mathlib's
  removable singularity theorem, and `sin(A - iB) sin(A + iB) = sin² A + sinh² B`.
- `M̂_a` from `sin² y = 1/2 - (e^{2iy} + e^{-2iy})/4`: modulation shifts of `P̂_a(ξ) = πe^{-2πa|ξ|}`
  (B1). For `|ξ| ≥ log N/2π` the three terms cancel because `cosh(a log N) - 1 = 2 sinh²(a log N/2)`.
  The values at `ξ = log n/2π` follow with `1/(4 sinh²(a log N/2)) = N^{-a}/(1 - N^{-a})²`.

**2.2 Identity (2.4).** For `δ' > δ > 0` and `t` real, with `s = 1/2 + δ + it`, `s' = 1/2 + δ' + it`
and `g(x) = ∫_δ^{δ'} P_a(x) da`:
`log(1/|ζ(s)|) = log(1/|ζ(s')|) + ∑_γ g(t - γ) + log|s(s-1)/(s'(s'-1))| + ((δ'-δ)/2) log π + log|Γ(s/2)/Γ(s'/2)|`.
**L** (`proof_identity_2_4` in `MertensNote/Proofs/Identity24.lean`), from **I** `ZetaHadamard.v1`
(copied as `Inputs.ZetaPartialFractions`, E2) and C1, under RH:
- E2 with `w = 0` fixes everything but a constant; C1, with `ζ'(0)/ζ(0) = log 2π` and `ψ(1) = -γ`
  (both in Mathlib), fixes the constant: `∑_ρ Re 1/(z - ρ) = Re(ζ'/ζ(z) + ψ(z/2 + 1)/2 + 1/(z - 1))
  - (1/2) log π`;
- under RH, `Re 1/(1/2 + a + it - ρ) = P_a(t - γ)`; integrating over `a ∈ [δ, δ']` gives
  `∑ m_ρ g(t - γ)`, the interchange justified by `∑_ρ |m_ρ|/(1/4 + γ²) < ∞` (from C1);
- for `t ≠ 0`, `log|ζ|`, `log|z - 1|` and `log|Γ(z/2 + 1)|` are antiderivatives along the segment;
  `t = 0` follows by continuity in `t` (the segment may pass through the pole).

The statement now excludes `s = 1` and `s' = 1` (30 November). There the right side of (2.4) is not
defined, and with Lean's junk values (`ζ(1) = (γ - log 4π)/2`, `log 0 = 0`) the identity as first
stated was false: at `δ = 1/2`, `t = 0` it fails for all but one `δ'`. No use of (2.4) needs
those points (Proposition 2.2 has `t > 0`; Lemma 2.5 excludes `s = 1`).

**2.3 The functions `m`, `g`, `w`.** `m = ∫_δ^{δ'} M_a da = g + w`, with `w(z) = sin²(z log N/2) W(z)`
and `W(z) = ∫_δ^{δ'} a da/((a² + z²) sinh²(a log N/2))` (`wfun`). On `ℝ`, `w = ∫_δ^{δ'} (M_a - P_a) da ≥ 0`
and `g(x) = ∫_δ^{δ'} P_a(x) da = gfun δ δ' x`.
- The Fourier pair (`MertensNote/Proofs/Transform.lean`, **L**): `hatM a N ξ`, the transform of `M_a` in
  the form of `fourier_majorant` (B1), vanishes for `|ξ| ≥ log N/2π` and is
  `π(e^{-2πa|ξ|} - q² e^{2πa|ξ|})/(1 - q)²` (`q = N^{-a}`) inside; `integral_hatM_exp`:
  `∫ M̂_a(ξ) e^{2πiξz} dξ = M_a(z)` for every complex `z` with `a² + z² ≠ 0`, computed directly
  (four exponential integrals over `[0, log N/2π]`). No Fourier inversion theorem or analytic
  continuation is needed. `m̂ = ∫_δ^{δ'} M̂_a da`.

**2.4 The explicit formula (2.5)**, from **I** `WeilExplicitFormula.v1` (`Theorem_12_13` in this
repository) applied to `F(x) = e^{2πitx} m̂(x)`. **L**, in three files:
- `MertensNote/Proofs/Ineq26.lean`: `F` is Lipschitz with support in `[-log N/2π, log N/2π]`, so it is
  a test function (`isTestFunctionNode_testF`, through `isTestFunctionNode_of_lipschitzWith`, copied
  from the `WeilExplicitFormula` library), and `Φ(s) = m(t + i(s - 1/2))` where `a² + (t + i(s -
  1/2))² ≠ 0` on `[δ, δ']` (`Phi_testF`: Fubini on `[δ, δ'] × [-log N/2π, log N/2π]` and
  `integral_hatM_exp`).
- `MertensNote/Proofs/Ineq26Terms.lean`: the terms of E3. On `ℝ`, `m = g + w` (`mfun_ofReal`) and
  `∫ m(v) e^{-2πivξ} dv = m̂(ξ)` (`fourier_mfun`, B1); `Φ(0) + Φ(1) = 2 Re m(t + i/2)` (`m(z̄) =
  m(z)‾`). The prime sum is finite: `m̂(log n/2π) = π I_n^{(δ')}` for `n < N` and `0` for `n ≥ N`
  (`prime_sum_testF`). The `Γ`-terms are `(1/2π) ∫ m(t - u)(Re ψ(1/4 + iu/2) - log π) du`
  (`integral_mR_digamma`, `re_gamma_terms`): **C**-A1 at `1/4 + iu/2` and at `1/4`, with `w = 4πx`,
  gives `Re ψ(1/4 + iu/2) - Re ψ(1/4) = 4π ∫₀^∞ K(x)(1 - cos 2πux) dx`, `K(x) = e^{-πx}/(1 -
  e^{-4πx})`; then Tonelli on `ℝ × (0, ∞)`, whose integrability comes from A1 (in `x`) and **C**-A2
  (in `u`, since `0 ≤ m ≤ C/(δ² + v²)`), and `∫ m(t - u) cos(2πux) du = cos(2πtx) m̂(x)`.
- `MertensNote/Proofs/Ineq26Proof.lean`: the zeros. Under RH `Φ(ρ) = m(t - γ) ≥ g(t - γ)` (`w ≥ 0`,
  `m_ρ ≥ 0`), so the partial sums of `∑ m_ρ g(t - γ)` over `|γ| ≤ T` are at most the real parts of
  those of E3; by dominated convergence for sums they tend to the sum of (2.4). The zero sets in
  bounded rectangles are finite (`zetaZeroesIn_finite`, copied from the `WeilExplicitFormula`
  library, which cannot be imported here).

**2.5 The `g`-terms.** **L** (`Ineq26Terms.lean`):
- `2 Re ∫_δ^{δ'} a/(a² + (t + i/2)²) da = log|s'(s'-1)| - log|s(s-1)|` (`two_re_gC`, `norm_sq_add`),
  because `a² + (t + i/2)² = (s_a - 1) s̄_a` with `s_a = 1/2 + a + it`;
- `∫ P_a = π` (`integral_poisson_eq_pi`), so `(1/2π) ∫ g(t - u) log π du = ((δ' - δ)/2) log π`;
- `(1/2π) ∫ g(t - u) Re ψ(1/4 + iu/2) du = log|Γ(s'/2)| - log|Γ(s/2)|` (`integral_gfun_digamma`):
  **C**-A2 integrated over `a` (Fubini), and the fundamental theorem of calculus for `log|Γ|`.

Together they cancel the last three terms of (2.4), leaving (2.6).

**2.6 Identity (2.6), as an inequality.** `ineq_2_6` in `MertensNote/Results.lean`: (2.6) for finite
`δ'`, with `-∑_γ w(t - γ) ≤ 0` dropped. **L** (`proof_ineq_2_6` in
`MertensNote/Proofs/Ineq26Proof.lean`), from **I** `WeilExplicitFormula.v1` (as **C**-E3,
`Inputs.WeilExplicitFormula`), (2.4), **C**-A1, **C**-A2 and **C**-B1. Standard axioms only.

**2.7 From (2.6) to (2.2).** **L** (`proof_proposition_2_2` in `MertensNote/Proofs/Prop22.lean`), from
`ineq_2_6`, Lemmas 2.1 and 2.4, **C**-B2, **C**-A5 and **C**-C2. The note lets `δ' → ∞` in (2.6) and then
bounds; here each term of (2.6) is bounded for finite `δ'` and the limit is taken at the end:
- `log(1/|ζ(s')|) ≤ log(σ'/(σ' - 1)) ≤ 1/(δ' - 1/2)` (C2);
- (iii): `|sin(z log N/2)|² ≤ cosh²(log N/4)` and `|a² + z²| ≥ t²` for `z = t + i/2`, then
  `∫_δ^{δ'} ≤ ∫_δ^∞`;
- (ii): Lemma 2.4 and `log(1 + y) ≤ √y` (from `e^x ≥ 1 + x + x²/2 + x³/6`), then `(1/2π)∫ w =
  κ(N, δ) - κ(N, δ')` (Lemma 2.1 and Tonelli) and `∫ w(v)√|v| dv ≤ π√2 J_{1/2}` (B2 and Tonelli).
  A5 (`Re ψ(1/4 + iy) ≥ ψ(1/4)`) gives the integrability of `w(t - u)(Re ψ(1/4 + iu/2) - log π)`.
  B2 gives the integrability of `P_a(v)√|v|`, since its integral `π√(2a)` is not `0`;
- the prime sum differs from `X(t)` by at most `∑_{n<N} Λ(n) n^{-1/2}|I_n - I_n^{(δ')}|`;
- `κ(N, δ') → 0`, `1/(δ' - 1/2) → 0` and `I_n^{(δ')} → I_n` (for `n < N` with `Λ(n) ≠ 0`).

**2.8 After Proposition 2.2.** The closed forms of `J_0` and `J_1`, used in Prop. 4.3, and
`J_{1/2} ≤ √(J_0 J_1)` (Cauchy–Schwarz): `weightJ_closed` in `MertensNote/Results.lean` (`coth v` is
written `cosh v / sinh v`). **L** (`proof_weightJ_closed` in `MertensNote/Proofs/WeightJ.lean`), with
no hypotheses: the primitives `-(2/ℓ) coth(aℓ/2)` and `(4/ℓ²)(-y coth y + log sinh y)`, `y = aℓ/2`,
and their limits `-2/ℓ` and `-(4/ℓ²) log 2` (Mathlib's `integral_Ioi_of_hasDerivAt_of_nonneg'`).
The Cauchy–Schwarz step is `√a ≤ (c + a/c)/2` integrated, with `c = √J₁/√J₀`. The series (2.3) is
used only in the numerics.

**2.9 Lemma 2.4** `Re ψ(1/4 + iy) ≤ log(1/4 + |y|)`. **L** (`proof_lemma_2_4` in
`MertensNote/Proofs/Digamma.lean`), from **C**-A3 (Binet, differentiated, and
`∫₀^∞ t/(e^{2πt}-1) dt = 1/24`) taken as a hypothesis. As in Appendix A, except that it works with
`|y|` throughout, and for `|y| > 1/4` it uses `log(1 + q) ≥ q/(1 + q)` and checks
`1/(6|y|) ≤ 2/(1 + 16y²) + 4|y|/(1 + 4|y|)²` by clearing denominators, in place of the note's case
analysis on `y ≤ 5/8`, `y ≤ 0.7`, `y > 0.7`.

**2.10 Lemma 2.5** `|ζ(σ+it)|^{-1} ≤ Z_0 = 16.34` for `1/2 < σ ≤ 1`, `|t| ≤ e²`. **L**
(`lemma_2_5_holds` in `MertensNote/Proofs/Lemma25.lean`, 1 December), from RH alone: no other input,
no information on the zeros, standard axioms only. The proof is not the note's (which uses (2.4) with
`δ' = 3/2`, C1, C2, A5 and `γ₁ = 14.1347…`, with a margin of `1.1·10^{-5}` that would need `γ_E` and
`log Γ(1/4)` to 7 digits). It goes as follows.
- Under RH, `1/ζ`, extended by `0` at the pole, is holomorphic on the open rectangle
  `U = (1/2, 1) × (-T, T)`, `T = 7.39 ≥ e²`, and continuous on its closure (at `s = 1` by
  `riemannZeta_residue_one`). By the maximum modulus principle
  (`Complex.norm_le_of_forall_mem_frontier_norm_le`) it suffices to show `|ζ| ≥ 50/817 = 1/16.34` on
  the boundary, and by `ζ(s̄) = conj ζ(s)` it suffices to take `t ≥ 0`.
- On the boundary, `ζ(s)` is compared with the Euler–Maclaurin main term `P(s)` with `N = 4` and
  Bernoulli terms up to `B₈` (`riemannZeta_EM8`, from `MertensNote/Numerics/EM2.lean`):
  `|ζ(s) - P(s)| ≤ 3/1250` on the closed rectangle.
- Three segments are checked in exact rational interval arithmetic, by the kernel
  (`decide +kernel`, about two and a half minutes): `σ = 1/2`, `0 ≤ t ≤ T` (26 boxes); `σ = 1`,
  `1/4 ≤ t ≤ T` (12 boxes); `t = T`, `1/2 ≤ σ ≤ 1` (one box). On each box
  `|P(s)| ≥ 50/817 + 3/1250`. The box arithmetic is `MertensNote/Numerics/ZetaBox.lean` (`n^{-s}` in
  polar form), on the interval layer copied from `Garald1/zeta-zero-locations`
  (`MertensNote/Numerics/PORTING.md`). The true minimum of `|ζ|` on the boundary is about `0.526`, so
  the boxes can be wide.
- The rest of the boundary, `σ = 1`, `0 < t < 1/4`, is next to the pole: Euler–Maclaurin with
  `N = 1` gives `|ζ(1 + it)| ≥ 1/|t| - 9/8 ≥ 23/8`.

The absence of zeros on the segment `σ = 1/2`, `|t| ≤ T`, is part of what the check proves.

## 2. Section 3: averaging over `t`

**The random model** (`MertensNote/Model.lean`). `θ` is a point of `P_N → ℝ`, `P_N` the primes
`p < N`, with law the product (`Measure.pi`) of the uniform distributions on `(0, 2π]`
(`volume[|Ioc 0 (2π)]`); `E F = ∫ F` against it. Every function of `θ` used is `2π`-periodic in each
coordinate, so this is the note's uniform distribution on the torus. `X`, `X̃`, `Y_p`, `G`, `v_j`
and `σ̃` are defined there. Every use is either a trigonometric polynomial (Lemma 3.2: Parseval) or
a product over primes (§3.1: independence); `MeasureTheory.integral_fintype_prod_eq_prod` gives the
latter. `X(t)` is `X` at `θ_p = t log p` (a reindexing of the sum over prime powers):
`dirichletX_eq_modelX` in `MertensNote/Proofs/MeanValue.lean`.

Lemma 3.2 and Proposition 3.3 take functions on `[t₁, ∞)` where the note has `[t₁, t₂)` with
`t₂ ≤ ∞`: the case `t₂ < ∞` is that of a function vanishing beyond `t₂`. Both statements also
assert the integrability of their left sides, so that a junk value of the integral cannot make them
vacuous.

**3.1 Lemma 3.1** (polynomial majorant of `e^x` for `x ≤ S`). **L** (`proof_lemma_3_1` in
`MertensNote/Proofs/Elementary.lean`), by comparing the series of `cosh` term by term.

**3.2 Lemma 3.2** (the mean value lemma). **L** (`proof_lemma_3_2` in
`MertensNote/Proofs/MeanValue.lean`), with no hypotheses: D2 (`MertensNote.Inputs.meanValueMV`) is
itself proved, from the ported Hilbert inequality. The steps are the note's:
- the expansion of `(X + c)^i` and `(c - X̃)^i` over words in the letters `1, e^{±ijθ_p}`, grouped
  by exponent vector `e`;
- Parseval on the torus (orthonormality of the characters for the model's law);
- `h(e) ≤ N^i` for every `e` that occurs, and `|ĉ(e)| h(e)^{1/4} ≤ d(e)` from the non-negativity
  of the coefficients of `c - X`;
- the gap `|log r_e - log r_{e'}| ≥ 1/(2√(h(e)h(e')))` (unique factorization, via
  `Nat.factorization`);
- the layer-cake formula (`MeasureTheory.lintegral_eq_lintegral_meas_lt`), for the measures
  `F(t) dt` and `dt` on `[t₁, ∞)`.

**3.3 Proposition 3.3** (3.2). **L** (`proof_proposition_3_3` in
`MertensNote/Proofs/Averaging.lean`), from Prop. 2.2 taken as a hypothesis, with Lemmas 3.1 and 3.2
(both proved). Lemma 3.1 needs `S ≥ 0`; the statement only asks `X ≤ S`, and `S ≥ 0` follows
because `E X = 0`. The measurability of `w` in (3.2) follows from the monotonicity of
`w(t)(t + 1/2)^κ`. The last assertion (any measurable `w`) now also states that `w/|ζ|` is
integrable, a strengthening made on 30 November so that the bound cannot hold only through the
junk value of a non-integrable integral.

**3.4 Lemma 3.4.**
- (i) **L** (`proof_lemma_3_4_i` in `MertensNote/Proofs/Subgaussian.lean`), from **C**-B3 taken
  as a hypothesis. B3 after `jθ ↦ θ` (periodicity) and independence
  (`MeasureTheory.integral_fintype_prod_eq_prod`) give `E e^{νZ_j} ≤ e^{ν² v_j/2}`. In place of the
  note's Hölder step, Jensen's inequality for `exp` with weights `√v_j/∑_i √v_i` gives the same
  bound. Both parts are instances of one lemma, `expect_exp_le`, for an arbitrary coefficient
  function.
- (ii) **L** (`proof_lemma_3_4_ii`).
- (iii) **L** (`proof_lemma_3_4_iii` in `MertensNote/Proofs/PartialSummation.lean`), from
  `Inputs.PsiBoundRS62`, a copy of the conclusion of **I** `RosserSchoenfeld1962.v1`. The summation
  by parts is over the integers: with `A(y) = ∑_{n ≤ y} a_n ≤ c y`, the potential
  `Φ(u) = (A(u) - cu) f(u) + c ∫_Y^u f` increases by at least `(A(w) - A(z)) f(w)` from `z` to `w`.
  Only monotonicity of `f` is used (`sum_mul_le_of_antitoneOn`).

## 3. Section 4: from `1/ζ` to `M(x)`

**4.1 Lemma 4.1** (Newman's contour). **L** (`proof_lemma_4_1` in
`MertensNote/Proofs/Newman.lean`), from Prop. 2.2, Lemma 2.5 and C2:
- (4.1): `G(s)(1 + s²/T²)` is entire, so Cauchy's formula on the circle
  (`DifferentiableOn.circleIntegral_sub_inv_smul`) gives `∮ G(s)K(s) ds = 2πi M(x)`. On the circle,
  `K(s) = 2 Re(s)/T²`.
- Replacing the arc `Re s ≥ σ` by the chord: `x^s K(s)/ζ(s)` is holomorphic on `Re s > 1/2` under RH,
  and has a primitive on a disc inside that half-plane containing `|s| ≤ T`, `Re s ≥ σ`
  (`DifferentiableOn.isExactOn_ball`). Both integrals are the difference of the primitive's values
  at `σ ± it₁`.
- Bounds for `G` and `H` (`MertensNote/Proofs/MoebiusBounds.lean`): `|μ| ≤ χ` (neither 4 nor 9
  divides `n`) and the count of such integers in an interval, which is **L** (`proof_chi_count`:
  periodicity modulo 36, then a kernel-checked finite check); `1/ζ = ∑ μ(n) n^{-s}` for `Re s > 1`
  gives `H`.
- The strip bound (`MertensNote/Proofs/ThreeLines.lean`): Phragmén–Lindelöf on a vertical strip
  (Mathlib's `PhragmenLindelof.vertical_strip`) for `f(s) = x^s (2π/(s + 2π - σ))^κ / ζ(s)`, with
  `1/ζ` extended by `0` at `s = 1`. `f` is bounded on the strip by Prop. 2.2 at `δ = Re s - 1/2`
  (`κ`, the `J_β` and the `a_n` decrease as `δ` increases); the line `Re s = σ` uses Lemma 2.5 for
  `|t| ≤ t₀` and Prop. 2.2 beyond; the line `Re s = c₁` uses C2.
- The arcs and the chord: elementary integrals (`∫ sec θ` through `log((1 + sin θ)/cos θ)`,
  `∫ dt/√(σ² + t²) = arsinh`). On the arc `0 ≤ Re s ≤ σ` the proof gets the factor `2/π` and uses
  `2/π ≤ 1` to reach the statement.

**4.2 Lemma 4.2** (`max X ≤ ∑ a_n ≤ …`). **L** (`proof_lemma_4_2` in
`MertensNote/Proofs/Asymptotic.lean`), from `Inputs.PsiBoundRS62`, as in the note:
- `a_n = Λ(n) f(n)` with `f(y) = y^{-1/2} I(y)`; the summation by parts of 3.4 (iii) at `Y = 2`,
  plus the term `n = 2` (`ψ(2) = log 2`), gives `∑ a_n ≤ c₀(2f(2) + ∫_2^N f)`;
- `2f(2)` by Lemma 3.4 (ii);
- `∫_2^N f`: the `a`-integral is split at `1/4`. For `a ≤ 1/4`, Fubini on `[2, N] × [δ, 1/4]`
  (continuous integrand), the exact `y`-integral `≤ (32/3) a N^{1/2-a}/(1 - N^{-a})²`, then
  `∫_δ^{1/4} a N^{-a}/(1 - N^{-a})² da = (α(N^{-δ}) - α(N^{-1/4}))/log² N`, from an explicit
  antiderivative. For `a ≥ 1/4`, a pointwise bound and `∫_2^N y^{-3/4} ≤ 4N^{1/4}`.

**4.3 Proposition 4.3** (1.5), `L ≥ 10^40` (`proposition_4_3 = theorem_1_1_tail`). **L**
(`proof_proposition_4_3` in `MertensNote/Proofs/Prop43.lean`), from Lemma 4.1, Prop. 2.2 and
Lemma 4.2, with the closed forms of 2.8; `proposition_4_3_of` in `MertensNote/Discharge.lean` takes
E2, E3 and `RosserSchoenfeld1962.v1` (Lemma 2.5 is proved). The parameters are the note's (`N = (L/24)²`,
`δ = log(3/2)/D`, `T = 8√x e^{-βL/D}`, so `N^{-δ} = 2/3`, `κ = log 3/D`, `coth v = 5`,
`J₀ = 8/D`, `J₁ = 4 log(27/4)/D²`); the integral over the segment is bounded by Prop. 2.2 as
`≤ 4 e^{R(t₀)+S} T^κ/κ` (the note: `(1/κ)(1 + σ/T)³ T^κ`). The numerics are cruder than the note's:
with `r = L^{1/8} ≥ 10^5`, `log L ≤ 8r` and `152 ≤ D ≤ 16r`, every term of Lemma 4.1 other than
`4x/(3T) = √x e^{βL/D}/6` is at most `e^{-6} √x e^{βL/D}`, by comparing exponents. Only `log 3 > 1`
and `1 < log(27/4) < 2` are needed; the coefficient of `L/D²` in the last term is below `-0.035`
(the note: `-0.164`). Standard axioms only.

**4.4 (4.2) and Lemma 4.4** (one parameter set on a whole interval of `L`). Statements in
`MertensNote/Model.lean` (`bound_4_2`, `lemma_4_4`), with `Admissible42` for the conditions on `δ`,
the partition and the parameters of the pieces, and `pieceSum42` for `∑_j (e^{C_j} F_j 𝔐_j + ω_j 𝔈_j)`.
Differences from the note: the pieces are numbered from `0`; `σ̃_j > 0` is required (the note's
`2k/σ̃²` is `∞` for `σ̃ = 0`, Lean's `0`); Lemma 4.4 states `|M(x)| ≤ √x e^G` in place of
`log(|M(x)|/√x) ≤ G` (no `log 0`), and its last claim, (1.4) with `c = G log L₁/L₁`, assumes
`G ≥ 0` (for `G < 0` it can fail). (4.2): **L** (`proof_bound_4_2` in
`MertensNote/Proofs/Bound42.lean`), from Lemma 4.1 and Proposition 3.3: the integral of Lemma 4.1
is at most that of `w/|ζ|` over `[t₀, ĀT̄)`, split along the partition; each piece by Proposition 3.3
with `w` restricted to it. Lemma 4.4: **L** (`proof_lemma_4_4` in `MertensNote/Proofs/Lemma44.lean`),
from (4.2) by monotonicity in `L`: `η` decreases (in place of the note's logarithmic derivative,
`1 + L ≤ (1 + L₁)e^{u/(1+L₁)}` and `log(2T/c₁) ≤ A(1 + u(1/2 + 1/L₁²)/A)` with `u = L - L₁`,
`A = log(2T₁/c₁(L₁)) ≥ 10`, against `e^{u/2}`), `Δ/√x ≤ Δ₁`, and `log L/L` decreases for `L ≥ e`
(Mathlib's `Real.log_div_self_antitoneOn`).

**4.5 Theorem 1.1.**
- `10^12 ≤ x ≤ exp(10^40)`: Lemma 4.4 on the 822 intervals of the small certificate (§4). Up to
  `10^219` (its sets 0–5, 52 intervals): **L** (`theorem_1_1_low_of` in `MertensNote/AveragedLow.lean`,
  2 December), from E2 and E3; sets 6–14 remain.
- Sharper constants decade by decade up to `10^50` (not in the note's statement; at Harald's suggestion,
  2 December): `theorem_1_1_decades` in `MertensNote/DecadesStatement.lean`, **L**
  (`theorem_1_1_decades_of` in `MertensNote/Decades.lean`), from E2 and E3 (§4).
- `log x ≥ 10^40`: Prop. 4.3; (1.4) with `c = 0.5` follows from it, since
  `(β/2) log log x ≤ (log log x - log 24)/2` once `log log x ≥ 71`: **L**
  (`bound_half_of_proposition_4_3`; with `bound_mono`, this gives all six clauses of (1.4) for
  `log x ≥ 10^40`).
- Nothing below `10^12`: since 1 December the theorem starts there (no Hurst node).

## 4. Numerics (§4.2 of the note)

There are two certificates, files of exact decimals (`cert_small.json` and `cert_pw.json` in the
note's code, both checked by `check_cert.py`):
- **The small certificate** (Theorem 1.1): 15 parameter sets, 822 intervals `[L₁, L₂]` covering
  `[12 log 10, 10^40]`, 171 pairs `(N, δ)`.
- **The certificate without averaging** (the last column of Table 2: `k_j = 0` for every piece, so
  `𝔐_j = e^{S*_j}` and `𝔈_j = 0`): 14 parameter sets, 8192 intervals covering `[16 log 10, 10^40]`,
  96 pairs `(N, δ)`. It gives `c = 0.95`, `0.85`, `0.8`, `0.7`, `0.6`, `0.5` from `x = 10^16`,
  `10^93`, `10^188`, `10^1260`, `10^(1.2·10^5)`, `10^(10^26)`.

Each splits into two parts, as the note says:
- **The model claims**, for each pair `(N, δ)`: enclosures of `κ`, `J_{1/2}`, `J_1` and
  `2 log cosh(log N/4)`, and upper bounds for `S*`; for the small certificate also for `σ̃` and
  `log G(λ)`, `λ = ±1, ±λ_j` (676 values of `G`). The note computes them from three ranges of
  primes: `p ≤ 10^3` exactly (for `G`, the trapezoidal rule with an aliasing bound);
  `10^3 < p ≤ 2·10^7` sieved (`π(2·10^7) = 1 270 607`) and grouped into 198 bins, with chord and
  tangent bounds; `p > 2·10^7` by Lemma 3.4(iii), for 91 of the 171 pairs of the small certificate
  and 64 of the 96 of the other. In the certificate without averaging every `N` is at most
  `e^{12.25}` for `x ≤ 10^1260`, so only primes below `2.1·10^5` occur there.
- **The rest:** `𝔐_j`, `𝔈_j`, `C_j`, `F_j`, `ω_j`, `Δ`, the bound `G` on each interval, and
  coverage. The note's checker does this in under 500 lines of decimal interval arithmetic; the
  awkward points are exp and log at huge arguments and `log k!` via Robbins.

**Plan (1 December).** Harald's suggestion: the model claims in Lean too, with the primes up to
`2·10^7` from a segmented sieve; the assembly and the version without averaging then follow. This
replaces the computation-justified node proposed earlier. In order:
1. **The certificate without averaging.** Its model claims are only `κ`, `J_{1/2}`, `J_1`,
   `log cosh` and `S*`, and up to `x = 10^1260` they involve only the primes below `2.1·10^5`. It
   gives the last column of Table 2 in Lean, and it exercises everything that the small certificate
   needs except `G` and `σ̃`.
2. **The primes up to `2·10^7`**, by a segmented sieve whose output is checked by the kernel:
   IEANTN's Comparator does not accept `native_decide`, which goes through `Lean.ofReduceBool`.
   Evaluating the weights `(log p)^m p^{-ν}` prime by prime in the kernel would be slow (`1.27·10^6`
   primes). A likely way is to bound the sums over each bin from prime counts on a finer grid and the
   monotonicity of the weights. The certificates have little room at the high end (the largest
   `G log L₁/L₁` are `0.59990` against `0.6` and `0.49988` against `0.5`), so these bounds must be
   nearly as tight as the note's.
3. **`G(λ)` and `σ̃`**: the trapezoidal rule with the aliasing bound for `p ≤ 10^3`, Lemma 3.4(i)
   beyond.
4. **The rest**, from the certificate files: elementary, given exp and log at large arguments.

**Done (2 December): `S*` for the certificate without averaging, below `10^1260`.** For the 27
pairs `(N, δ)` of its sets 0–3 (`N = e^{k/4}`, `2.75 ≤ log N ≤ 12.25`, `δ` as in the certificate),
`MertensNote/Numerics/SPairs.lean` proves `∀ θ, modelX N δ θ ≤ S` (`sBounds`). Each `S` is below
the certificate's `S*` (by `1.4·10^-5` to `4.2·10^-4`, relatively), so the certificate's check of
`G` holds with them. Each is a certificate checked by the kernel (`decide +kernel`; standard
axioms only), about 8 minutes for all 27 on one core, at most 5.3 GB of memory. The parts:
- `Proofs/ISeries.lean`: the series (2.3) for `I(y)`, with explicit tails.
- `Numerics/Fixed.lean`, `Numerics/IEval.lean`: 64-bit fixed point on `Nat` (the kernel multiplies
  and divides those with GMP; no `ℚ` normalisation), `e^{-t}` by Taylor with the remainder of
  `Real.exp_bound`, and enclosures of `I(y)` from (2.3).
- `Proofs/Convexity.lean`: `I` is convex on `[A, B]` for `1 < A ≤ B < N` (the integrand
  `y^{-a} - y^a N^{-2a}` is convex in `y ≤ N` for every `a > 0`); `(log y) y^{-1/2}` is convex and
  decreasing for `log y ≥ 8/3`, and `I` decreases (Lemma 3.4 (ii)), so their product `f` is convex;
  chord bounds on a bin need only the number and the sum of its primes.
- `Proofs/TrigMax.lean`: bounds for `max_θ -∑ b_j cos jθ`: one harmonic; two harmonics exactly
  (`b_1 - b_2` if `b_1 ≥ 4b_2`, else `b_2 + b_1²/8b_2`), the others by `∑ |b_j|`; and the node
  bound: the maximum over the `2·257` nodes `2 arctan(i/256)` and `π` minus them, plus
  `∑ |b_j| ((j/q)²/2 + (j/q)³/4)` (at a maximizer the derivative vanishes). The cosines at these
  nodes are rational, `T_j((q² - i²)/(q² + i²))`, computed on integers.
- `Numerics/Sieve.lean`: the primes below `M` as the bits of one number, proved correct, and the
  number and sum of the primes of a range. Up to `2.1·10^5` one segment suffices.
- `Numerics/SBound.lean`: the checker and its soundness (`Cert.sound`). The primes `p < 1000` one
  at a time, with the method chosen by the certificate; the primes `1000 ≤ p < N`, which have one
  harmonic, in bins of ratio about `1.02`, by the chord bound. Logarithms and `y^{-1/2}` are not
  computed in Lean but checked (`y e^{-ℓ_lo} ≥ 1 ≥ y e^{-ℓ_hi}`, and by squaring).
- `Numerics/SData/`: the certificates, written by `scripts/gen_sbound.py` from the note's
  `cert_pw.json`; `scripts/sbound_ref.py` transcribes the Lean functions in Python, only to fill in
  the numbers. The checks are split into chunks to keep each kernel call small.

The other model quantities of these pairs are elementary: with `u = N^{-δ}` and `w = -log(1 - u)`,
`κ = w/log N`, `J₀ = 4u/((1 - u) log N)`, `J₁ = (4/log² N)(uδ log N/(1 - u) + w)` and
`J_{1/2} ≤ √(J₀J₁)` (`Numerics/ModelBounds.lean`, from the closed forms of `Proofs/WeightJ.lean`).
`Numerics/SData/Model.lean` checks fixed-point bounds for `w` for the 27 pairs.

With these `S` in place of the certificate's `S*` (and its other model claims), the note's checker
`check_cert.py` passes on sets 0–3: worst `c` = `0.949948`, `0.849844`, `0.799847`, `0.771237`
against `0.95`, `0.85`, `0.8`, `0.8`.

**Done (2 December): `pointwise_low`.** `MertensNote/PointwiseLow.lean` proves
`pointwise_low_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
pointwise_low` (standard axioms only): (1.4) with `c = 0.95` for `10^16 ≤ x ≤ 10^1260`, `0.85` from
`10^93` and `0.8` from `10^188`. It uses `lemma_4_4_of`, `lemma_3_4_i_holds` (for the hypothesis on
`σ̃_j` in `Admissible42`, with `σ̃_j = max(σ̃, 1)`; `σ̃` does not enter `G` when `k_j = 0`), the bounds
`S` above, and a check of `G` on the 229 intervals of the certificate. The parts:
- `Numerics/ExpSq.lean`: `e^{z/2^64}` for `z : ℤ`, as `(e^{z/2^76})^{2^12}`, with the Taylor series of
  `Fixed.expNeg` and twelve squarings, rounded up or down. Large values are natural numbers, so the
  relative precision (about `3·10^-15`) does not depend on the size of the argument. Logarithms are
  checked through it (`logLe`, `logGe`).
- `Numerics/GBound.lean`: the checker. For each interval it computes an upper bound `U` for the
  argument of the logarithm in `G` (Lemma 4.4) and checks `U ≤ e^Λ` with `Λ ≤ c L₁/log L₁`:
  - `(e^l/6)(1 + η₁)`, with `log(2T₁/c₁) ≤ log 16 + L₁/2 - l`;
  - `e^{-L₁/2}Δ`, with `K' ≤ 2c₁(c₁ - σ)/(0.999π)` (as `T₁ ≥ e^{10}`),
    `log((T₂ + 2π)/2π) ≤ log(T₂/2π) + 2π/T₂`, and `M_σ` from the bound for `R(e²)` below;
  - `(e^{δL₂}/π)(Z₀ arsinh(t₀/σ) + Z₀t₀√(σ² + t₀²)/T₁²)`, with `arsinh` from a checked logarithm and
    the second term at most `Z₀e²(e² + 1)e^{-20}`;
  - `Σ`, from the closed form of `F_j` (`Proofs/PieceIntegral.lean`), without loss: below the top,
    `F_j = e^{κb_{j+1}}(Ā²(1 - e^{-κΔ_j})/κ - (e^{2b_{j+1}}/T̄²)(1 - e^{-(κ+2)Δ_j})/(κ + 2))`,
    `Δ_j = b_{j+1} - b_j`; for the piece that reaches `ĀT̄`,
    `F_m = Ā²(ĀT̄)^κ(2/(κ(κ + 2)) - ρ^κ/κ + ρ^{κ+2}/(κ + 2))`, `ρ = e^{b_m}/ĀT̄`. `C_j` comes from
    `R(e^b) = J_{1/2}/√(2e^b + 1) + 2cosh²(log N/4)J₁e^{-2b}`, with `1/√(2e^b + 1)` checked by
    squaring (the cruder `e^{-b/2}/√2` loses `10^-4` in `c` at `10^16`, more than the room), and
    `log(1 + e^{-b}/2) ≤ e^{-b}/2`.
  The quantities of each piece (`κ`, `J₀`, `J₁`, `J_{1/2}`, `cosh²`, `C_j + S_j`, `M_σ`, …) are checked
  once per set (`Piece.ok`, `PSet.ok`).
- `Numerics/GSound.lean`, `Numerics/GInterval.lean`: the soundness (`Iv.G_le`, `Iv.mertens_le`) and
  the covering by chained intervals (`chain_bound`).
- `Numerics/GData/`: the data, written by `scripts/gen_gbound.py` from `cert_pw.json` and
  `SData/`; `scripts/gbound_ref.py` transcribes the Lean functions in Python, only to choose the data
  (the piece `j₀` used in `Δ`, the piece that reaches `ĀT̄`, the checked logarithms). About 40 s of
  kernel time for the 229 intervals, at most 4.2 GB of memory.
- The intervals are those of `cert_pw.json`, except the last: its `L₂` is the double just below
  `1260 log 10` (by `2·10^-13`), and it is extended to just above (the note's certificate continues
  with set 4). The check passes there with room (`c = 0.7712`).

The worst `c` of the Lean bounds are `0.949953`, `0.849843`, `0.799847`, `0.771238`, against `0.95`,
`0.85`, `0.8`, `0.8` (the note's checker: `0.949948`, `0.849844`, `0.799847`, `0.771237`).

**Done (2 December): `G(λ)` for the small certificate, sets 0–5.** For each of the 71 pairs
`(N, δ)` of sets 0–5 (`2.75 ≤ log N ≤ 14.75`) and each `λ` that the certificate uses with it
(`±1`, `±λ_j`), `GCert.G_fin` gives `G(λ) ≤ GFin` (standard axioms only). The logarithms of these
bounds exceed the certificate's `log G` by at most `1.33·10^-4` (at `log N = 14.75`); the checks of
the rows with `k_j ≥ 1` are still to be redone with them. The parts:
- `Proofs/Trapezoid.lean`: for a trigonometric polynomial `Y` of degree `< n/K`, the mean of
  `e^{λY}` over the circle is at most the mean of the Taylor polynomial `P_K(λY)` over `n` nodes
  plus `2X^{K+1}/(K+1)!`, `X ≥ |λY|` (`mean_exp_le`); the error of evaluating at nearby points
  (`|cos ja - cos jb| ≤ j²|cos a - cos b|`).
- `Numerics/SIv.lean`, `Numerics/MGF.lean`: `g_p(λ) = E e^{λY_p}` for the primes `p < min(N, 1000)`,
  with `n = 2^k` nodes (`k ≤ 11`). The cosines at the nodes come from a rotation in integer interval
  arithmetic (Chebyshev's recursion in the index blows up the intervals); `Y_p` is evaluated at the
  rational points `x_i` of these intervals, exactly, with Chebyshev polynomials. The moments
  `∑_i Y_p(x_i)^m` serve every `λ`. The kernel's `ℤ` arithmetic is slow, so signs and magnitudes are
  kept apart, on `ℕ` (`gM_leS`).
- `Numerics/GModel.lean`: `G(λ) = ∏_p g_p(λ)` (independence), the primes `p ≥ 1000` being left to
  Lemma 3.4 (i) (`GCert.G_le`).
- `Numerics/GTail.lean`: the factor `exp((λ²/2)(∑_j √v_j)²)` for `p ≥ 1000`: `v_1` by the chord bound
  for the convex `f²` on bins of ratio about `1.02`, `v_2` prime by prime (`TailCert.tail_le`,
  `GCert.G_fin`).
- `Numerics/SegSieve.lean`, `Numerics/Swar.lean`: the primes of a bin `(A, A + W]` from a segmented
  sieve that marks multiples of the primes up to `√(A + W)` only, then counted and summed by the
  population count "in a register": `log₂ W` rounds of operations on whole numbers, which the kernel
  does with GMP (`binCS_eq`). `Sieve.primeMask M` runs out of memory above `M ≈ 1.5·10^6` (the kernel
  keeps every intermediate, `√M` numbers of `M` bits), and testing the bits one at a time costs the
  kernel about 18 KB per bit.
- `Numerics/GMData/`, `Numerics/GTData/`: the data, written by `scripts/gen_gmodel.py` from
  `cert_small.json` (`scripts/mgf_ref.py` transcribes the Lean functions in Python). About 22
  minutes of kernel time for `GMData` (at most 5.2 GB) and 7 for `GTData` (4.5 GB).

**Done (2 December): `S` and `σ̃` for the same 71 pairs.**
- `Numerics/SMid.lean`: `CertM`, as `SBound.Cert` with the segmented sieve, and with the second
  harmonic of the primes `1000 ≤ p < √N`: there `a_p ≥ 4a_{p²}` (as `I` decreases and `p ≥ 16`), so
  `max Y_p = a_p - a_{p²}` (`modelY_le_two`), and lower bounds for the `a_{p²}` are subtracted.
  `Numerics/SMData/`, by `scripts/gen_smid.py`: every `S` is below the certificate's `S*`
  (by `1.4·10^-5` to `3·10^-4`, relatively). About 24 minutes of kernel time, at most 4.3 GB.
- `Proofs/ConvexitySig.lean`, `Numerics/SigBound.lean`: `σ̃ = ∑_j √(T_j/2)`; the primes `p < 1000`
  term by term, the primes `p ≥ 1000` by chord bounds for `g(y) = (log y)² y^{-1/2} I(y)²` (the square
  of the convex, decreasing `(log y) y^{-1/4} I(y)`) for `j = 1`, and prime by prime for `j = 2`
  (`SigCert.sound`). `Numerics/SigData/`, by `scripts/gen_sigma.py`: at most `7·10^-13` above the
  certificate's `σ̃` (relatively), and below it from `N = e^7` on.

With these `S`, `σ̃` and `G` in place of the certificate's model claims (`scripts/stage1_model.py`),
the note's checker passes on sets 0–5: worst `c` = `0.923917`, `0.847790`, `0.799447`, `0.699626`,
`0.599882`, `0.499855` against `0.93`, `0.85`, `0.8`, `0.7`, `0.6`, `0.5`. It needs the tail bound
`cosh V - P_k(V) ≤ (V^{2k+2}/(2k+2)!)/(1 - V²/((2k+3)(2k+4)))` for the 12 rows with `V < 2k + 2`
(with `cosh V` instead, sets 0–5 fail).

**Done (2 December): Theorem 1.1 up to `10^219` (`theorem_1_1_low`).** `MertensNote/AveragedLow.lean`
proves `theorem_1_1_low_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
theorem_1_1_low` (the six clauses of (1.4), for `x ≤ 10^219`), by the checker of `pointwise_low`
extended to pieces with `k_j ≥ 1`:
- `Numerics/GBound.lean`: a piece now also carries `k_j`, `c_j`, `λ_j`, bounds for `G(±1)`,
  `G(±λ_j)` and `σ̃`, and `Sm`, `lE` with `𝔐_j ≤ e^{Sm}` and `𝔈_j ≤ e^{lE}`, checked by `Piece.mOk`:
  `ϱ ≤ min(cosh V, tail)/P_k(λV)` with `V = S + c` and the tail bound when `V² < (2k+3)(2k+4)`,
  `P_k(λV)` from below term by term, and `μ₁² = min(2k/σ̃², N^{1/2})`, `μ₂² = min(2k/σ̃², λ²N^{1/2})`
  as in `frakE`. The piece's `C_j + Sm` replaces `C_j + S_j` in `F_j`'s term, so the closed forms of
  `F_j` are used as before; `Δ` still uses `S_j`. The term `ω_j 𝔈_j ≤ Ā² e^{C_j + κ_j b_j - b_j + lE}`
  is one exponential: `ω_j` alone is far below `2^{-64}` for the last pieces (about `e^{-194}` at
  `b_j ≈ 207`), and with `𝔈_j` in fixed point the bound fails on set 5 (`c` up to `2.5`). For `k_j = 0`
  the new fields have defaults (`Sm = S_j`) and nothing changes; `GData/` is as before.
- `Proofs/RhoBounds.lean`: the tail bound for `cosh V - P_k(V)` (from the series of `cosh` and a
  geometric series). `Numerics/GSoundK.lean`: `ϱ ≤ rhoH`, `𝔐_j ≤ e^{Sm}`, `𝔈_j ≤ e^{lE}`,
  `ω_j ≤ Ā² e^{omArg}` and the term of a piece (`Piece.term_le`); `GInterval.lean` takes the model
  bounds of the pieces as a hypothesis (`Piece.ModelOK`, trivial for `k_j = 0`).
- `Numerics/GModelK.lean`: `Piece.modelOK_of`, the model bounds of a piece from `GCert.G_fin` (at the
  indices of `±1`, `±λ_j` among the certificate's `λ`s) and from the bound for `σ̃` of `SigData/`.
- `Numerics/AvData/`: the 6 sets (86 pieces, 66 with `k_j ≥ 1`) and the 52 intervals, written by
  `scripts/gen_avg.py` (which also chooses `Sm`, `lE`, the piece `j₀` of `Δ` and the top piece, with
  `scripts/gbound_ref.py`). About 1 minute to build all of it; at most 4.7 GB of memory,
  most of it the imported data of `GMData/`, `GTData/`, `SMData/`, `SigData/`.
- The intervals are those of the certificate, except the last of set 5: its `L₂` is the double just
  below `219 log 10`, and it is extended to just above (the certificate continues with set 6).

The worst `c` of the Lean bounds are `0.923926`, `0.847898`, `0.799450`, `0.699630`, `0.599886`,
`0.499856`, against `0.93`, `0.85`, `0.8`, `0.7`, `0.6`, `0.5` (the note's checker, with the same
model values: `0.923917`, `0.847790`, `0.799447`, `0.699626`, `0.599882`, `0.499855`).

**Done (2 December): (1.4) decade by decade up to `10^50` (`theorem_1_1_decades`).** On each decade
`10^k ≤ x ≤ 10^(k+1)`, `12 ≤ k ≤ 49`, (1.4) holds with a constant `c_k` (`decadeConstants`): `0.922`,
`0.896`, `0.877`, `0.858`, `0.842`, … , `0.735` for `k = 24` (where `theorem_1_1` has `0.8`), … , `0.610`
for `k = 40`, … , `0.567` for `k = 49`. These are close to the pointwise values `c(x)` of Table 1 of the note
at `x = 10^k` (for example `c(10^25) = 0.7239`, `c(10^40) = 0.6089` there; `c_25 = 0.725`, `c_40 = 0.610`
here).
- The certificate `Numerics/DecData/cert_dec.json`: one parameter set per decade, made with the note's code
  (the table rows of `tables.Table(δ_i)`, `δ_i = 0.075 · 1.12^{-i}`, `i` chosen per decade to minimize the
  largest `c` on it; a greedy grid with target `c_k = ⌈1000(c + 0.0004)⌉/1000`, with `T ≥ e^{10}`
  imposed), in the format of `cert_small.json`; the note's checker `check_cert.py` passes on it. 38 sets,
  221 intervals, 109 pairs `(N, δ)` with `log N ≤ 10`.
- The model bounds: 44 of the pairs are pairs of sets 0–5; the other 65 continue `SMData/` and `SigData/`
  (`SM71`–`SM135`, `SG71`–`SG135`), and 73 new certificates for `G(λ)` continue `GMData/` and `GTData/`
  (`G71`–`G143`, `T71`–`T143`: the new pairs, and the old pairs whose `λ`s differ), written by
  `scripts/gen_dec_model.py`.
- `Numerics/DecData/`: the sets and intervals (`scripts/gen_dec.py`); for each decade, a chain made of its
  intervals and those of the next decade (whose constant is smaller). At two intervals of decade 15 the
  parameter `l` is moved by `10^-5`: there `log(ĀT̄)` is too close to an end `b_j` of a piece for the check
  to tell which piece reaches it.
- One change to the checker was needed: in `ω_j 𝔈_j`, the factor `Ā² - e^{2b_j}/T̄²` is now bounded
  with the subtraction (`e^{2b_j}/T̄² ≥ e^{2(b_j - log T̄)}`, `Piece.omega_le`) instead of by `Ā²`; for a
  piece starting just below `ĀT̄` the factor is small (at decade 12, `e^{-3.6}`), and without it decades
  12 and 13 fail (by `0.005` in `c`).

The worst `c` of the Lean bounds is below `c_k` on every decade, by `2.2·10^-4` to `6.9·10^-4`
(`scripts/gen_dec.py` prints them).

**Done (2 December): `S` for the pairs of sets 7–14 with `log N ≥ 21` (89 pairs).**
`Numerics/SRS.lean`: `X(θ) ≤ ∑_{n<N} a_n` for every `θ` (`modelX_le_sum`: the `a_{p^j}` are `≥ 0`), and,
by Lemma 3.4 (iii) at a point `Y ∈ (1, 2)` (where `ψ(Y) = 0`), `∑_{n<N} a_n ≤ c₀ (√Y I(Y) + ∫_Y^N f)`,
`f(y) = y^{-1/2} I(y)`, `c₀ = 1.03883` (`sum_coeffA_le`): the bound of the proof of Lemma 4.2, with the
integral bounded by chords of `s ↦ I(e^s)`, which is convex for `s ≤ log N`
(`Proofs/ConvexityLog.lean`, `convexOn_weightI_exp`), between nodes `log Y = s₀ < ⋯ < s_m = log N`
(`I(N) = 0`): `∫_{e^a}^{e^b} f ≤ c_a (4D - 2E_a) + c_b (2E_b - 4D)`, `E_t = e^{t/2}`,
`D = (E_b - E_a)/(b - a)` (`integral_fI_le_chord`). The certificates (`SRS.Cert`, checked one segment of
at most 80 nodes at a time) are in `Numerics/SRSData/`, written by `scripts/gen_srs.py`: 11403 nodes,
steps `0.01 s` (and `4` below `log N - 40`); about 7 minutes to build, 4.3 GB of memory for set 7 (most
of it the imports). These `S` exceed the same bound computed in floating point (with `Y = 2`) by at most
`3.3·10^-5` (relatively), and the certificate's `S*` by `1.1·10^-2` (`log N = 21.5`) down to `9·10^-6`
(`log N = 188`). The note's checker with them, and with `σ̃` and the factor of the primes `p ≥ 1000` in
`G(λ)` computed from Rosser–Schoenfeld above `999` instead of from a table of primes, gives the same worst
`c` on sets 7–14 as with the certificate's values, except set 7: `0.499871` instead of `0.499823`. For the four pairs of set 7 with `log N < 21` and the seven of set 6 this
bound is too weak, and they need the prime-by-prime bounds of `SBound`/`SMid`.

**Done (2 December): (1.4) with `c = 1/2` for `15127984.06… ≤ log x ≤ 10^40` (sets 9–14).**
`MertensNote/AveragedHigh.lean` proves `mertens_sets_9_14_of (hE1 hE2 hE3) (hRH)`: under RH,
`|M(x)| ≤ √x exp((1/2) log x/log log x)` for `log x` from the start of set 9 (`15127984.06…`) to
`10^40`, from E1 (RS62), E2 and E3, with the standard axioms only. The model bounds for the 76 pairs
of sets 9–14:
- `Numerics/SmallL.lean`, the primes `p < 1000` (pairs checked by `Pair.okL`): `p^h < N ≤ p^{h+1}`,
  and bounds for `a_{p^j}` and `a_{p^j}² p^{j/2}`, `j ≤ h`, through bounds `cs_j ≥ I(p^j)` (checked by
  `Ihi`) for `j ≤ J0` (`p^j ≤ 10^6`), and through Lemma 3.4 (ii), `a_{p^j} ≤ 1/((1 - u)² j p^{j/2})`,
  beyond (`bounds_le`). They are computed along the lists, so that the kernel does each `j` once.
- `Proofs/BigPrimes.lean`, `Numerics/BigL.lean`, the primes `p ≥ 1000`: Lemma 3.4 (iii) (θ version)
  from `Y ∈ [997, 1009)`, `θ(Y) ≥ ∑_{p<1000} ll_p`, for `log y · I(y^j)² y^{-β}`, `β = j` (`v_j`) and
  `β = j/2` (`W_j`): for `j = 1` with chords of `s ↦ I(e^s)²` (convex for `s ≤ log N`), the steps
  shrinking near `log N`, where `I(e^s)²` vanishes to second order; for `j ≥ 2` with `I(y^j) ≤ I(Y^j)`
  and closed forms (`BigCert.sound`).
- `Numerics/ModelL.lean`: `SigL` (`σ̃ ≤ ∑_j t_j`, `W_j ≤ t_j²`), `GItem` (`G(λ) ≤ e^{lg}`: the primes
  `p < P1` by `e^{|λ| ∑_j a_j}`, the others by Lemma 3.4 (i)), `pair_sound`.
- `Numerics/ModelLData/`: the certificates (`scripts/gen_modell.py`), about 40 minutes to build with
  a peak of 5 GB of memory (`set_option Elab.async false`: one kernel check at a time).
- `Numerics/AvLData/`: the 77 pieces (`GBoundL.PieceL`), the 6 sets and the 723 intervals of sets
  9–14, chained up to `L₂ ≥ 10^40` (`scripts/gen_avgl.py`), about 3 minutes.
Against the certificate's values: `σ̃` is larger by `0.06%` to `1.1%`; `G(±1)`, with every prime in
Lemma 3.4 (i), by `59%` to `78%`; `G(±λ_j)`, with every prime below `1000` bounded by
`e^{|λ| ∑_j a_j}`, by `1.3%` to `5.4%` (`14.5%` for `log N = 31.5`). The pair `log N = 173` belongs to
sets 13 and 14; its piece in set 14 uses the `λ_j` of set 13 (`6311232968.09…` instead of
`2541728024549.5…`), which the checks allow. The worst `c` of each set is the certificate's to six
digits (`0.499733`, `0.499686`, `0.499838`, `0.499714`, `0.499781`, `0.499457`). For sets 7 and 8 the bound
`e^{|λ| ∑_j a_j}` for `p = 2` is too weak: `Numerics/ModelLM.lean` (`GItemM`) bounds `g_p(λ)` for the
primes below `1000` by moments (as `MGF.GPrime`) where `|λ| ∑_j a_j ≤ 25` and `2^{12}` nodes suffice;
with it (and the certificate's `S` for the four pairs with `log N < 21`), the note's checker gives
`0.499875` on set 7 and `0.499323` on set 8 (2 December).

**Done (3 December): Theorem 1.1, (1.4) (`theorem_1_1`).** `MertensNote/TheoremOneOne.lean` proves
`theorem_1_1_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
(hE3 : Inputs.WeilExplicitFormula) : theorem_1_1` (standard axioms only). Below `10^219` it is
`theorem_1_1_low`; beyond, (1.4) with `c = 1/2` (`mertens_half_of`), which gives the six clauses
because `bound c x` increases with `c` (`bound_mono`): set 6 for `log x` from `504.266…` (just below
`219 log 10`) to `1512.79…` (`mertens_set_6_of`), sets 7 and 8 to `15127984.06…`
(`mertens_sets_7_8_of`), sets 9–14 to `10^40` (`mertens_sets_9_14_of`), and Proposition 4.3 beyond
(`bound_half_of_proposition_4_3`). The parts for sets 6–8:
- `Numerics/TabChecks.lean`: the bins of `CertM`, `SigCert` and `TailCert` from the table of primes
  (`PrimeTable/`, 502 bins up to `2·10^7`): `tabHas` looks a bin up, and the sieve runs only for a bin
  that is not in the table (the last one). The table gives the value of the sieve's expression
  (`binCS_of_tabHas`), so the new checks imply the old ones (`check_of_checkT`) and the soundness
  theorems apply unchanged.
- `Numerics/STab.lean`: `CertT`, `S ≥ max X` for `1000 < N ≤ 10^9`, as `CertM` with the bins up to
  `min(N, 2·10^7)` from the table and the points `p²` checked in chunks; for `N > 2·10^7`, the primes
  beyond `Y = 2·10^7` as in the note, by Lemma 3.4 (iii) with `θ` from `Y` (`tail_le`): the integral by
  chords of `s ↦ I(e^s)` (`SRS.walk_sound`), and `θ(Y)` from below by the logarithms of the primes below
  `1000` and, for each bin `(A, B]`, its number of primes times a lower bound for `log A`
  (`binTheta_le`).
- `Numerics/TabData/` (`scripts/gen_tab.py`): `S` for the 7 pairs of set 6 and the 4 pairs of set 7
  with `log N < 21` (`S6_j`, `S7_j`); `σ̃` (`Sig6_j`), `G(λ)` for the primes below `1000` (`G6_j`,
  `GCert`) and the primes `p ≥ 1000` in `G(λ)` (`T6_j`, `TailCert`) for set 6. The `S` are below the
  certificate's `S*` by `2·10^-5` to `3.2·10^-4` (relatively), except the two with `N > 2·10^7`, above it
  by `1.5·10^-4` and `1.6·10^-4`. About 28 minutes to build, at most 5.9 GB of memory (for `σ̃` and
  `G` of the largest pair of set 6, `log N = 16.75`).
- `Numerics/AvData6/Set6.lean` (`scripts/gen_avg6.py`): set 6 with the checker of sets 0–5
  (`GBound`): worst `c = 0.499716`. With the checker of sets 9–14 (`GBoundL`) set 6 fails, even with the
  certificate's own model values (`0.500289`).
- `Numerics/ModelLData/MM07.lean`, `MM08.lean`, `MM07s.lean` (`scripts/gen_modelm.py`): `G(±1)`,
  `G(±λ_j)` and `σ̃` for the 17 pairs of sets 7 and 8, through `ModelLM.GItemM`: for each prime below
  `1000`, moments on its first `H` harmonics where they are feasible, with `e^{|λ| ∑_{j > H} a_j}` for
  the others; `e^{|λ| ∑_j a_j}` otherwise. The checks of the moments are split among kernel calls by an
  estimate of the kernel's memory. For the four pairs of set 7 with `log N < 21` the bounds for
  `I(p^j)` are computed for every `j ≤ h` (with Lemma 3.4 (ii) beyond `p^j ≤ 10^6`, set 7 fails, at
  `0.500008`). About 35 minutes to build, at most 5.6 GB.
- `Numerics/AvLData78/` (`scripts/gen_avgl78.py`): sets 7 and 8 with `GBoundL`: worst `c = 0.499874`
  and `0.499323`.

## 5. Order of work

- **Library chat:** A1–C2 (`MertensNote/TASK_classical_inputs.md`).
- **Here, done (30 Nov):** D1 and D2, from `calr3/ternary-goldbach` (`MertensNote/Hilbert/`);
  Lemma 3.1, Lemma 3.4 (ii), the `χ`-count; Lemma 3.4 (iii) and Lemma 4.2 (from RS62); Lemma 2.1
  (from B1), Lemma 2.4 (from A3) and Lemma 3.4 (i) (from B3); Lemma 3.2 (no hypotheses);
  Prop. 3.3 (from Prop. 2.2); identity (2.4) (from `ZetaHadamard.v1` and C1); Lemma 4.1 (from
  Prop. 2.2, Lemma 2.5 and C2); Prop. 2.2 from (2.6) (`ineq_2_6`), Lemmas 2.1 and 2.4, B2, A5 and C2;
  (2.6) from `WeilExplicitFormula.v1` (E3), (2.4), A1, A2 and B1; (4.2) from Lemma 4.1 and
  Prop. 3.3; Lemma 4.4 from (4.2); the closed forms of 2.8; Prop. 4.3 from Lemma 4.1, Prop. 2.2 and
  Lemma 4.2 (1 December); Lemma 2.5 (1 December, 2.10).
  All with the standard axioms only.
- **Library chat, 30 Nov:** A1–C2 proved on `mv-lemma-12-14` (`514bed8`, `8deecf8`, `9d7991c`,
  `f0ed8c5`), at the ICERM fork's versions; ported here the same day (`MertensNote/Classical/`),
  after merging `main` (`PartialFractions.lean`, which C1 uses). For that, `MertensNote/Hilbert/` no
  longer imports all of Mathlib (see its `PORTING.md`): `Mathlib.Analysis.BoundedVariation` clashed
  with the `WeilExplicitFormula` library.
- **Here, then:** Lean statements of every numbered result of §§2–4 (as with 12.13, for Harald to read),
  then proofs in an order that never waits on the library chat:
  1. Lemma 3.1, Lemma 3.4(ii), the `χ`-count, Lemma 3.4(iii), Lemma 4.2, (4.2), Lemma 4.4 (done).
  2. Lemma 2.1 (done) and Lemma 3.2 (done).
  3. Prop. 2.2 (done from (2.6)) and (2.6) (done, from `WeilExplicitFormula.v1`, (2.4), A1, A2, B1).
  4. Prop. 3.3 (done), Lemma 2.4 (done), Lemma 2.5 (done), Lemma 4.1 (done), Lemma 4.2 (done),
     Prop. 4.3 (done).
  5. The numerics and the assembly (§4): `pointwise_low` (2 December); `G(λ)` for sets 0–5 of the
     small certificate (2 December); `S` and `σ̃` for them (2 December); Theorem 1.1 up to `10^219`
     (`theorem_1_1_low`, 2 December); (1.4) decade by decade up to `10^50` (`theorem_1_1_decades`,
     2 December); sets 9–14 (`mertens_sets_9_14_of`, 2 December); sets 6–8 and Theorem 1.1, (1.4)
     (`theorem_1_1_of`, 3 December). (1.5) is Proposition 4.3 (`proposition_4_3_of`).
- **Laptop (later):** Task 8. `ZetaZeroLocations.v1` is no longer needed here (2.10).

## 6. Decisions for Harald

1. Where the code lives: branch `mertens-note` of `Garald1/WeilExplicitFormula` (agreed on
   30 November), library `MertensNote`.
2. The family name and source of the IEANTN node. This depends on whether the note becomes a paper
   or an appendix to Chirre–Helfgott. The Lean work does not depend on it.
3. Numerics: in Lean, starting with the certificate without averaging (Harald, 1 December; §4).

## 7. Theorem 1.2 (QRH(7/8))

Added 4–5 December 2026, at Harald's request ("if QRH(7/8), then …"). The statements are in
`QRH/Statement.lean` (`QuasiRH`, `theorem_1_2`, `theorem_1_2_tail`, `proposition_2_6`,
`lemma_2_5_qrh`, `lemma_4_1_qrh`) and `QRH/ModelQ.lean` (the model with the coefficients `a*_n`,
and Lemmas 3.2, 3.4 (i), Prop. 3.3, (4.2), Lemma 4.4 under QRH(7/8)). The proofs:
`theorem_1_2_of hE1 hE2 hE3` (`QRH/TheoremOneTwo.lean`) and `theorem_1_2_tail_of hE1 hE2 hE3`
(`QRH/TailQ.lean`), with the same E1–E3 as Theorem 1.1.

- **Prop. 2.6** (`QRH/Prop26.lean`, with `Majorant`, `Strip`, `Sech`, `SechSqrt`, `Conv`, `Identity`,
  `Explicit`, `Zeros`). Step (iii) uses `w̃(z) + w̃(z + 3i/4) = w_δ(z + 3i/8) + w_δ̄(z + 3i/8)`
  (`wfunQ_add_shift`) and `Re w̃(t - i/4) ≥ 0`: half of the note's term, and neither `t ≥ t₀` nor
  the integrals of `|S_η(v + i/2)|` are needed. The note (5 December) now gives this argument.
- **Lemma 2.5** (`Lemma25Q`), **Lemma 4.1** (`NewmanQ`, `ThreeLinesQ`), **§3–4** (`MeanValueQ`,
  `Lemma34Q`, `AveragingQ`, `Bound42Q`, `Lemma44Q`, `DischargeQ`). Lemma 4.4 needs `L₁ ≥ 16` (with
  `T = 8e^{L/8 - l}`, `η` decreases in `L` only for `L` larger than about 8); the note now says so.
- **`log x ≥ 10^10`** (`AsymptoticQ`, `TailQ`): as Prop. 4.3, with Lemma 4.2 for `a*_n`.
- **Numerics** (`QRH/Num/`), for the certificate of the note (`scripts/qrh_cert/`: 10 parameter
  sets, 52 intervals covering `85 log 10 ≤ log x ≤ 10^10`, 432 pairs `(N, δ)`). As for Theorem 1.1,
  the model quantities are recomputed from the primes, not taken from the certificate:
  - `S*` (`CoefQ`, `FastI`, `ConvexityQ`, `SmallQ`, `TrigQ`, `BinsQ`, `TailQ`, `SBoundQ`): one file per
    pair, `Data/S/P<d>_<k>.lean` (`scripts/gen_qrh_s.py`); the primes up to `2·10^7` through the 502
    bins of `Numerics/PrimeTable`, Lemma 3.4 (iii) beyond.
  - `σ̃*` and `G*(±1)`, `G*(±λ)` (`BigQ`, `SigQ`, `GQ`): `Data/M/Q<d>_<k>.lean`, 411 files
    (`scripts/gen_qrh_m.py`). In `G*`, the primes `p < 1000` with `p² ≥ N` go with the larger ones
    into Lemma 3.4 (i); for the others, moments where these beat `e^{|λ| ∑_j a*_{p^j}}`, and
    otherwise `e^{λ B_p}` with `B_p ≥ max Y*_p` for `λ > 0`, `e^{|λ| ∑_j a*_{p^j}}` for `λ < 0`. The
    22 pairs with `N < 1000` check `σ̃*` and `G*` against their certificate with one end of the bins
    added (`NoBigQ.lean`): `SCertQ.bigOk` looks at the last end, and they have none.
  - The bound `G` of Lemma 4.4 (`GBoundQ`, `GSoundQ`, `GSoundQK`, `PieceSpecQ`, `GIntervalQ`):
    `Data/G/Set<i>.lean` and `Chain.lean` (`scripts/gen_qrh_g.py`, with the reference
    `scripts/gboundq_ref.py`). Largest `G log L₁/L₁` on the three chains (`c = 0.2`, `0.1`, `0.05`):
    `0.197408`, `0.098680`, `0.049486`.
  - Cost (5 December, 2 cores, 8 GB): about 12 core-hours for `Data/S` (at most 8 minutes per file),
    6 for `Data/M` (at most 6 minutes), and 3 s to 3 minutes per set in `Data/G`; at most 6.2 GB
    (`Set9`). `#print axioms theorem_1_2_of`: `propext`, `Classical.choice`, `Quot.sound`.

**Done (6 December): Theorem 1.1 restated (`theorem_1_1_v2`, `StatementV2.lean`).** Under RH, (1.4) with
`c = 0.877` from `10^14`, `0.75` from `10^23`, `0.5` from `10^73`: `theorem_1_1_v2_of` in `TheoremOneOne.lean`,
from E1–E3, assembled from `theorem_1_1_v2_low_of` (`TheoremOneOneLow.lean`: `theorem_1_1_low` and the
decades 14, 15, 23–27 of `theorem_1_1_decades`), `theorem_1_1_v2_mid_of` and `theorem_1_1_v2_of_parts`
(`TheoremOneOneParts.lean`). The column "with averaging" of Table 2 (eight clauses) is `table_2_of`. These are
the IEANTN nodes `MertensBoundsUnderRH_low`, `MertensBoundsUnderRH_mid` and `MertensBoundsUnderRH`.

