# Task for Claude Code: the primes up to 2·10^7, counted and summed in bins

*From the claude.ai chat that is formalizing the Mertens note, 2 December 2026.*

## Context

The formalization of the note *Explicit bounds for the Mertens function under the Riemann
hypothesis* lives on branch `mertens-note` of `Garald1/WeilExplicitFormula`, library `MertensNote`
(see `MertensNote/BLUEPRINT.md`, §4). Theorem 1.1 is proved there up to `x = 10^219` (sets 0–5 of the
note's certificate). Sets 6–14 (up to `log x = 10^40`) use pairs `(N, δ)` with `N` up to `e^188`. For
each of their 100 pairs, the model bounds (`S ≥ max X`, `σ̃`, the variances `v_j` of Lemma 3.4 (i))
need sums of convex or monotone weights over the primes `1000 < p ≤ 2·10^7` (beyond `2·10^7` the
note uses Rosser–Schoenfeld). Those sums are bounded bin by bin from the number and the sum of the
primes of each bin (chord bounds), as in `MertensNote/Numerics/GTail.lean` (`TBin`).

Today every certificate re-sieves its bins in the kernel. For 100 pairs up to `2·10^7` that is
wasteful: the counts and sums do not depend on the pair. **This task is one kernel-checked table of
them, shared by all pairs.**

## Where and how

- Branch: create `mertens-primetable` from `mertens-note` (at `1e10dd5` or later). Add **new files
  only**: `MertensNote/Numerics/PrimeTable/*.lean` and `scripts/gen_primetable.py`. Do not change
  existing files, not even `MertensNote.lean`; the other chat will integrate the table.
- Versions: those of the branch (`lean-toolchain`, `lakefile.toml`).
- No `sorry`. **No `native_decide`** (IEANTN's Comparator rejects `Lean.ofReduceBool`): use
  `decide +kernel`. Axioms only `propext`, `Classical.choice`, `Quot.sound`; check with
  `#print axioms`.
- Every file starts with the four-line header used in the repository (copyright, license, `Authors:
  Harald Helfgott`).
- Python may compute anything; only the kernel's checks count.

## The bins

`e_0 = 999`; `e_{i+1} = max(e_i + 1, ⌊51 e_i/50⌋)` while this is below `2·10^7`; the last end is
`2·10^7`. That gives **502 bins** `(e_i, e_{i+1}]`, from `(999, 1018]` to `(19835855, 20000000]`; the
widest has 388 938 numbers. This is the rule of `bin_ends` in `scripts/gen_sbound.py` (ratio `1.02`),
so the bins agree with those of the existing certificates.

```python
from fractions import Fraction as Fr
ends, e = [999], 999
while True:
    nxt = max(e + 1, int(Fr(e) * Fr(102, 100)))
    if nxt >= 20_000_000:
        break
    ends.append(nxt)
    e = nxt
ends.append(20_000_000)
assert len(ends) == 503
```

Check values: the 502 bins hold 1 270 439 primes (`π(2·10^7) = 1 270 607`, `π(999) = 168`), whose sum
is 12 272 577 741 925.

## What to prove

The interface below is what the other chat will use; keep the names and statements. Implementation
details (file split, chunk sizes) are yours.

```lean
/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SegSieve
import MertensNote.Numerics.Swar

namespace MertensNote.PrimeTable

open Finset

/-- A bin `(A, B]`, with the number `cnt` and the sum `sum` of its primes. -/
structure PBin where
  A : ℕ
  B : ℕ
  cnt : ℕ
  sum : ℕ
  deriving Repr, DecidableEq

/-- The primes up to `⌊√(2·10^7)⌋ = 4472`, for the segmented sieve. -/
def tableDs : List ℕ := Sieve.smallPrimes 4472

/-- The check of a bin, as in `TBin.ok` (`GTail.lean`): the primes of `(A, B]` from the segmented
sieve `Sieve.segPrime`, counted and summed by `Swar.binCS`. -/
def PBin.ok (b : PBin) : Bool :=
  1 ≤ b.A && b.A < b.B && b.B ≤ 20000000 &&
    Swar.binCS (Sieve.segPrime b.A (b.B - b.A) tableDs) b.A (b.B - b.A) == (b.cnt, b.sum)

/-- **One bin.** -/
theorem PBin.spec {b : PBin} (h : b.ok = true) :
    ((Ioc b.A b.B).filter Nat.Prime).card = b.cnt ∧
      ∑ p ∈ (Ioc b.A b.B).filter Nat.Prime, p = b.sum := by
  sorry -- from `Swar.binCS_eq` and `Sieve.testBit_segPrime` (with `Sieve.mem_smallPrimes`,
        -- `Sieve.smallPrimes_sorted`; `p * p ≤ B ≤ 2·10^7` forces `p ≤ 4472`)

/-- Consecutive bins share their ends. -/
def chained : List PBin → Bool
  | b :: c :: rest => b.B == c.A && chained (c :: rest)
  | _ => true

/-- The 502 bins (data). -/
def primeTable : List PBin := sorry -- the data, assembled from the chunk files

theorem primeTable_ok : primeTable.all PBin.ok = true := sorry      -- the chunks' checks
theorem primeTable_chained : chained primeTable = true := sorry      -- `decide +kernel`
theorem primeTable_first : primeTable.head?.map (·.A) = some 999 := sorry
theorem primeTable_last : primeTable.getLast?.map (·.B) = some 20000000 := sorry
theorem primeTable_length : primeTable.length = 502 := sorry
theorem primeTable_total : (primeTable.map (·.cnt)).sum = 1270439 := sorry

end MertensNote.PrimeTable
```

(The `sorry`s mark what you fill in; none may remain.)

## Suggestions

- `MertensNote/Numerics/GTail.lean` (`TBin.ok`, `TBin.sum_le`) shows how `PBin.spec` goes:
  `Swar.binCS_eq` with the predicate `Nat.Prime`, and `Sieve.testBit_segPrime` for its hypothesis.
- Put `PBin`, `PBin.ok`, `PBin.spec` and `chained` in `PrimeTable/Bins.lean`. Put the data in chunk
  files `PrimeTable/Dnn.lean`, each importing only `Bins.lean` (not the previous chunk), so that
  `lake` can check them in parallel; `PrimeTable/Table.lean` imports them all and assembles
  `primeTable` and the theorems.
- In each chunk, one `decide +kernel` per group of bins, of total width at most a few hundred
  thousand; near `2·10^7` that is one bin per call. The kernel keeps every intermediate value of a
  call, so memory, not time, is the limit: on the other chat's machine a single `lean` process is
  killed near 5.8 GB. Measure the widest bin alone first.
- `scripts/gen_primetable.py` computes the counts and sums (a plain sieve), writes the Lean files and
  `PrimeTable/table.json` (the list of `[A, B, cnt, sum]`), and asserts the check values above.

## Deliverable

Push `mertens-primetable` and report the commit, the build time of the table (`lake build
MertensNote.Numerics.PrimeTable.Table`, from a state where the rest of the library is built), the
peak memory of the largest file, and the output of `#print axioms` for `PBin.spec` and
`primeTable_ok`.
