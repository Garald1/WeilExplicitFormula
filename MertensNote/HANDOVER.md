# Handover, 5 December 2026: the Mertens note → IEANTN → Palomar

For the next session (another account). Written at the end of the session that finished the Lean
proof of Theorem 1.2.

## Update, 6 December 2026 (read this first)

- **Theorem 1.1 is restated** (Harald, 6 December): under RH, (1.4) with `c = 0.877` for `x ≥ 10^14`,
  `c = 0.75` for `x ≥ 10^23`, `c = 0.5` for `x ≥ 10^73`, and (1.5) as before. 10^14 is where a Rocq
  check of `M(x)` by others is to end; the old six clauses stay in Table 2 of the note.
  - Lean: `StatementV2.lean` (`theorem_1_1_v2`, `table_2`, `theorem_1_1_v2_low`, `theorem_1_1_v2_mid`,
    `logEndMid`); proofs in `TheoremOneOneLow.lean` (sets 0–5 + decades 14, 15, 23–27),
    `TheoremOneOneParts.lean` (Mid: sets 6–8; Main: sets 9–14, Prop. 4.3 and the assembly, no import
    of the sets 0–5 or decade data) and `TheoremOneOne.lean` (`theorem_1_1_v2_of`, `table_2_of`, and the
    old `theorem_1_1_of`). Standard axioms only.
  - **`Statement.lean` is frozen too**: about 1600 modules import it, all numerics data included, so
    editing it rebuilds everything (~25 core-hours). New statements go in new files.
- **The copies of IEANTN's zeta vocabulary are renamed** (Harald's go-ahead, 6 December):
  `IEANTNZeta.lean` now declares them in namespace `MertensNote.ZetaVocab` instead of `IEANTN`, and
  the seven files that opened `IEANTN` open `MertensNote.ZetaVocab`. In namespace `IEANTN` they
  clashed with IEANTN's Vocabulary in the node solutions. This rebuilt everything downstream; the
  Theorem 1.1 closure was rebuilt here, **the QRH data (`QRH/Num/Data`, ~18 core-hours) was not and is
  stale in this workspace**. Rebuild it before any local work on Theorem 1.2.
- **Step 1 is done** (`COMPARATOR_TIMINGS.md`). Lean's replay is single-threaded and costs about the
  kernel time of the closure; aim for at most ~2 h of replay per node.
- **Step 2, three IEANTN nodes** (names chosen by Harald): `MertensBoundsUnderRH_low` (Theorem 1.1 for
  `x ≤ 10^219`; imports E2, E3), `MertensBoundsUnderRH_mid` (`c = 1/2` for `10^219 ≤ x`,
  `log x ≤ B = 2030443649883725/2^27`, the exact end of set 8; imports E1–E3) and `MertensBoundsUnderRH`
  (Theorem 1.1, (1.4) and (1.5); imports the two others and E1–E3). Estimated Lean replay: about 1.3–1.8 h,
  1.5 h and 1.1 h. `IEANTN.mertens` is added to Vocabulary (`IEANTN/Vocabulary/Mertens.lean`).
  - The work is on the branch `mertens-bounds-under-rh` of the fork `Garald1/ieantn` (pushed, no pull
    request). The solutions require this repository at `8cfcab3`; all three build there, and
    `ieantn.py check` and `ieantn.py progress` pass (every compared theorem proved, no `sorry`).
  - Next: Comparator, through IEANTN's verification workflow (a maintainer dispatches it). Estimated
    per job, at this machine's speed: build about 1–1.5 h on 4 cores, Lean replay as above, NanoDa up
    to about the same again spread over 4 threads; peak memory near 6 GB for NanoDa and more for
    Comparator's own replay (16 GB on the runner).
  - **No pull request yet**: IEANTN takes only results tied to published or preprint literature, and
    the note is not public. Harald decides when.
- **The note** (`mertens_note_qrh.tex` of 6 December, with Harald) has the new Theorem 1.1, Table 2 with
  all clauses, the decade certificate in §4.2 and §5.5 updated; red placeholders for the Rocq check to
  10^14 (authors, reference), the FFT-and-interpolation threshold, and the commit in §5.5.

## State (5 December)

- **The note** (*Explicit bounds for the Mertens function under the Riemann hypothesis*, by
  Claude): the latest source is `mertens_note_qrh.tex` of 5 December 2026, which Harald has. It is
  not in this repository. §5.5 describes the formal verification and still has the red mark
  "[Status as of 5 December 2026, to be updated.]".
- **Lean** (this repository, branch `mertens-note`, library `MertensNote`; `lake build MertensNote`):
  - Theorem 1.1: `theorem_1_1_of hE1 hE2 hE3 : theorem_1_1` (`TheoremOneOne.lean`; statement in
    `Statement.lean`), and `proposition_4_3_of … : theorem_1_1_tail`.
  - Theorem 1.2: `theorem_1_2_of hE1 hE2 hE3 : theorem_1_2` (`QRH/TheoremOneTwo.lean`) and
    `theorem_1_2_tail_of` (`QRH/TailQ.lean`); statements in `QRH/Statement.lean`.
  - `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`.
  - Toolchain: Lean `v4.34.0-rc2`, Mathlib `71a80585`, the same as IEANTN.
- **E1–E3** are `MertensNote.Inputs.PsiBoundRS62`, `ZetaPartialFractions` and `WeilExplicitFormula`
  (`Inputs.lean`). They are verbatim copies of the IEANTN conclusions
  `RosserSchoenfeld1962.v1.equation_3_35`, `ZetaHadamard.v1.logDeriv_partial_fractions` and
  `WeilExplicitFormula.v1.theorem_12_13`.
  - In teorth/IEANTN `main` (354ab6c, 5 December), `ieantn.py report` gives all three as "fully
    verified in Lean".
  - The upstream conclusions were still identical to the copies on 5 December.
- **E2 and E3 in this repository:** both of the following typecheck (imports
  `WeilExplicitFormula.NumberTheory.WeilExplicitFormula.Main` and `….PartialFractions`):
  - `WeilExplicitFormula.logDeriv_partial_fractions : MertensNote.Inputs.ZetaPartialFractions`
  - `WeilExplicitFormula.theorem_12_13_of_residueTheorem : ResidueTheoremRectangle →
    MertensNote.Inputs.WeilExplicitFormula`
  - The residue theorem for rectangles is IEANTN's `ContourIntegration.v1`.
- **Kernel time (2 cores, 8 GB):**
  - The numerics of Theorem 1.2 take about 18 core-hours: `QRH/Num/Data/S` 12 h (longest file 495 s,
    `S/P0_27`) and `Data/M` 6 h.
  - Per parameter set, counting the S and M files of its pairs (pairs shared between sets are counted
    in each), in core-hours: Set0 0.63, Set1 0.63, Set2 0.81, Set3 0.99, Set4 1.27, Set5 1.53,
    Set6 2.46, Set7 3.02, Set8 4.16, Set9 6.47.
  - Peak memory is 6.2 GB (`Data/G/Set9`).
  - The numerics of Theorem 1.1 take about 3 core-hours, by the figures in `BLUEPRINT.md`.

## Plan (agreed with Harald, 5 December 2026)

1. **Time a Comparator verification** on something heavy, before anything else: one QRH data
   module, and the numerics of Theorem 1.1.
   - A verification is a build, then a replay by Lean's kernel, then a replay by NanoDa;
     IEANTN requires `enable_nanoda: true`.
   - IEANTN's job runs on GitHub's `ubuntu-latest` with `timeout-minutes` at most 360
     (`.github/workflows/verify.yml`).
   - `scripts/verify-comparator.sh` needs Linux with Landlock, and cargo, go, lake, python3.
   - **Done 6 December 2026; results in `COMPARATOR_TIMINGS.md`.** Lean's replay is single-threaded
     and costs about the kernel time of the closure (3.62 h for Theorem 1.1), so Theorem 1.1 does
     not fit in one job either; aim for at most about 2 h of replay per node. The split of
     Theorem 1.1 is still to be decided with Harald.
2. **Theorem 1.1 as an IEANTN node.** Harald chooses the family name.
   - Conclusions (`def _ : Prop`) for (1.4) and (1.5), in Mathlib and IEANTN Vocabulary, importing
     the three conclusions above.
   - The Solution is a Lake project that requires this repository at a pinned, published commit.
     Template: `Solutions/ZetaHadamard.v1` (`lakefile.toml` with
     `[[require]] name = "WeilExplicitFormula"`, `git = …`, `rev = …`; `comparator.json` with
     `"enable_nanoda": true`).
   - Follow IEANTN's `CLAUDE.md`, `CONTRIBUTING.md` and `docs/NODES.md`: run `fingerprint` and
     `gen-challenges`.
   - Never write a receipt, never set `justification: lean-comparator` by hand, never hand-edit
     `Challenge.lean` or `fingerprints.json`.
   - Do not commit `STATE.md`, `GRAPH.md`, `docs/graph.html` or `docs/nodes/`.
3. **Palomar's size limits.** Every Lean source file has at most 10,000 lines; the Challenge has
   at most 1,000 lines and 100 KiB.
   - Two files are over: `Numerics/ModelLData/M12.lean` (15,299 lines) and `M13.lean` (21,830).
   - Split them by changing `scripts/gen_modell.py`. Every other file is under the limit.
4. **Theorem 1.2** cannot be verified as one node in 6 hours.
   - Split it, for example: one node per parameter set, each concluding the bound of Lemma 4.4 on
     that set's intervals, and one node assembling the chains and the tail.
   - Sets 8 and 9 may need splitting further. Decide after step 1.
5. **Spin-off to Palomar:** `python scripts/ieantn.py spinoff <conclusion> --out <dir> --compile`.
   - It vendors and composes the verified solutions, so the submission's hypotheses are only
     those IEANTN has not verified; here there would be none.
   - Write `lakefile.toml`, `lake-manifest.json` and `formalization.yaml` by hand. Palomar asks
     for a plain-language account of each theorem, the AI and human review roles, and any fidelity
     gaps (palomar-registry.org/how-to-submit).

## Steps that need a browser (Harald's GitHub sign-in): do these in a session with Claude in Chrome

- Opening the pull requests on teorth/IEANTN, from a branch of the fork `Garald1/ieantn`. Sessions
  here could not push to teorth/IEANTN; do not work around that.
- Requesting the IEANTN verification, if `ieantn.py verify` cannot dispatch it. A maintainer
  approves it in any case.
- The Palomar submission (browser submitters sign in with GitHub).

## Conventions

- **Git:**
  - Commits in this repository as `Garald1 <harald.helfgott@gmail.com>`.
  - Push to `mertens-note` only, never to `main`.
  - No pull requests or issues on other people's repositories without Harald's go-ahead.
- **Frozen files:** do not change `MertensNote/QRH/Num/{SBoundQ,BigQ,SigQ,GQ}.lean` or anything they
  import (that includes `Statement.lean`, `Results.lean`, `Inputs.lean` and `IEANTNZeta.lean`). The 843 data modules depend on them, and rebuilding takes about 18 core-hours. New code
  goes in new files.
- **Lean:**
  - `decide +kernel`, never `native_decide`.
  - Every Lean file needs the four-line copyright header with `Authors:`.
- **Harald's preferences:**
  - No invented references, theorem or section numbers; cite the people whose work is used.
  - BibTeX author and editor fields with initials only.
  - Formalize what he gives; ask before any genuinely new argument.
