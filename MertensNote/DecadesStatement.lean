/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Statement

/-!
# (1.4) decade by decade, from `10^12` to `10^50`

Under RH, (1.4) holds on each decade `10^k ≤ x ≤ 10^(k+1)`, `12 ≤ k ≤ 49`, with its own constant `c_k`. The
constants come from one parameter set per decade (`Numerics/DecData/cert_dec.json`), each made with the tables of
the note's code for the smallest constant on that decade. They are smaller than the step function of
`theorem_1_1` on every decade (for example `c_24 = 0.735`, where `theorem_1_1` has `0.8`).
-/

namespace MertensNote

/-- `(k, c_k)` for `k = 12, …, 49`: the constant of (1.4) on the decade `10^k ≤ x ≤ 10^(k+1)`. -/
def decadeConstants : List (ℕ × ℚ) :=
  [(12, 0.922), (13, 0.896), (14, 0.877), (15, 0.858), (16, 0.842), (17, 0.826),
   (18, 0.813), (19, 0.797), (20, 0.784), (21, 0.770), (22, 0.758), (23, 0.747),
   (24, 0.735), (25, 0.725), (26, 0.715), (27, 0.706), (28, 0.697), (29, 0.688),
   (30, 0.679), (31, 0.670), (32, 0.662), (33, 0.655), (34, 0.648), (35, 0.641),
   (36, 0.635), (37, 0.628), (38, 0.622), (39, 0.616), (40, 0.610), (41, 0.604),
   (42, 0.599), (43, 0.594), (44, 0.589), (45, 0.585), (46, 0.580), (47, 0.576),
   (48, 0.572), (49, 0.567)]

/-- **(1.4) decade by decade.** Under RH, `|M(x)| ≤ √x exp(c_k log x/log log x)` for
`10^k ≤ x ≤ 10^(k+1)`, for each `(k, c_k)` of `decadeConstants`. -/
def theorem_1_1_decades : Prop :=
  RiemannHypothesis → ∀ p ∈ decadeConstants, ∀ x : ℝ, 10 ^ p.1 ≤ x → x ≤ 10 ^ (p.1 + 1) →
    |mertens x| ≤ bound p.2 x

end MertensNote
