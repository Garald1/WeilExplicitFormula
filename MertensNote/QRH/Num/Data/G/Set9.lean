/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/

import MertensNote.QRH.Num.Data.S.P0_19
import MertensNote.QRH.Num.Data.S.P0_20
import MertensNote.QRH.Num.Data.M.Q0_22
import MertensNote.QRH.Num.Data.M.Q0_24
import MertensNote.QRH.Num.Data.M.Q0_27
import MertensNote.QRH.Num.Data.M.Q0_29
import MertensNote.QRH.Num.Data.M.Q0_34
import MertensNote.QRH.Num.Data.M.Q0_40
import MertensNote.QRH.Num.Data.M.Q0_41
import MertensNote.QRH.Num.Data.M.Q0_45
import MertensNote.QRH.Num.Data.M.Q0_46
import MertensNote.QRH.Num.Data.M.Q0_49
import MertensNote.QRH.Num.Data.M.Q0_50
import MertensNote.QRH.Num.Data.M.Q0_54
import MertensNote.QRH.Num.Data.M.Q0_59
import MertensNote.QRH.Num.Data.M.Q0_62
import MertensNote.QRH.Num.Data.M.Q0_63
import MertensNote.QRH.Num.Data.M.Q0_66
import MertensNote.QRH.Num.Data.M.Q0_67
import MertensNote.QRH.Num.Data.M.Q0_82
import MertensNote.QRH.Num.Data.M.Q0_97
import MertensNote.QRH.Num.Data.M.Q0_108
import MertensNote.QRH.Num.Data.M.Q0_110
import MertensNote.QRH.Num.Data.M.Q0_120
import MertensNote.QRH.Num.Data.M.Q0_126
import MertensNote.QRH.Num.Data.M.Q0_130
import MertensNote.QRH.Num.Data.M.Q0_134
import MertensNote.QRH.Num.Data.M.Q0_138
import MertensNote.QRH.Num.Data.M.Q0_144
import MertensNote.QRH.Num.Data.M.Q0_150
import MertensNote.QRH.Num.Data.M.Q0_156
import MertensNote.QRH.Num.Data.M.Q0_166
import MertensNote.QRH.Num.Data.M.Q0_172
import MertensNote.QRH.Num.Data.M.Q0_176
import MertensNote.QRH.Num.Data.M.Q0_180
import MertensNote.QRH.Num.Data.M.Q0_184
import MertensNote.QRH.Num.Data.M.Q0_190
import MertensNote.QRH.Num.Data.M.Q0_196
import MertensNote.QRH.Num.Data.M.Q0_202
import MertensNote.QRH.Num.Data.M.Q0_210
import MertensNote.QRH.Num.Data.M.Q0_214
import MertensNote.QRH.Num.Data.M.Q0_216
import MertensNote.QRH.Num.Data.M.Q0_222
import MertensNote.QRH.Num.Data.M.Q0_226
import MertensNote.QRH.Num.Data.M.Q0_230
import MertensNote.QRH.Num.Data.M.Q0_236
import MertensNote.QRH.Num.Data.M.Q0_240
import MertensNote.QRH.Num.Data.M.Q0_244
import MertensNote.QRH.Num.Data.M.Q0_252
import MertensNote.QRH.Num.Data.M.Q0_256
import MertensNote.QRH.Num.Data.M.Q0_260
import MertensNote.QRH.Num.Data.M.Q0_264
import MertensNote.QRH.Num.Data.M.Q0_268
import MertensNote.QRH.Num.Data.M.Q0_276
import MertensNote.QRH.Num.Data.M.Q0_284
import MertensNote.QRH.Num.Data.M.Q0_292
import MertensNote.QRH.Num.Data.M.Q0_300
import MertensNote.QRH.Num.Data.M.Q0_308
import MertensNote.QRH.Num.Data.M.Q0_316
import MertensNote.QRH.Num.Data.M.Q0_324
import MertensNote.QRH.Num.Data.M.Q0_332
import MertensNote.QRH.Num.Data.M.Q0_340
import MertensNote.QRH.Num.Data.M.Q0_348
import MertensNote.QRH.Num.Data.M.Q0_356
import MertensNote.QRH.Num.Data.M.Q0_360
import MertensNote.QRH.Num.Data.M.Q0_368
import MertensNote.QRH.Num.Data.M.Q0_376
import MertensNote.QRH.Num.Data.M.Q0_384
import MertensNote.QRH.Num.Data.M.Q0_392
import MertensNote.QRH.Num.Data.M.Q0_400
import MertensNote.QRH.Num.Data.M.Q0_404
import MertensNote.QRH.Num.Data.M.Q0_412
import MertensNote.QRH.Num.Data.M.Q0_420
import MertensNote.QRH.Num.Data.M.Q0_428
import MertensNote.QRH.Num.Data.M.Q0_440
import MertensNote.QRH.Num.Data.M.Q0_452
import MertensNote.QRH.Num.Data.M.Q0_456
import MertensNote.QRH.Num.Data.M.Q0_460
import MertensNote.QRH.Num.Data.M.Q0_464
import MertensNote.QRH.Num.Data.M.Q0_468
import MertensNote.QRH.Num.Data.M.Q0_476
import MertensNote.QRH.Num.Data.M.Q0_480
import MertensNote.QRH.Num.Data.M.Q0_488
import MertensNote.QRH.Num.Data.M.Q0_492
import MertensNote.QRH.Num.Data.M.Q0_496
import MertensNote.QRH.Num.Data.M.Q0_504
import MertensNote.QRH.Num.Data.M.Q0_508
import MertensNote.QRH.Num.Data.M.Q0_516
import MertensNote.QRH.Num.Data.M.Q0_528
import MertensNote.QRH.Num.Data.M.Q0_536
import MertensNote.QRH.Num.Data.M.Q0_540
import MertensNote.QRH.Num.Data.M.Q0_544
import MertensNote.QRH.Num.Data.M.Q0_556
import MertensNote.QRH.Num.Data.M.Q0_560
import MertensNote.QRH.Num.Data.M.Q0_564
import MertensNote.QRH.Num.Data.M.Q0_576
import MertensNote.QRH.Num.Data.M.Q0_580
import MertensNote.QRH.Num.Data.M.Q0_584
import MertensNote.QRH.Num.Data.M.Q0_592
import MertensNote.QRH.Num.Data.M.Q0_604
import MertensNote.QRH.Num.Data.M.Q0_612
import MertensNote.QRH.Num.Data.M.Q0_628
import MertensNote.QRH.Num.Data.M.Q0_632
import MertensNote.QRH.Num.Data.M.Q0_636
import MertensNote.QRH.Num.Data.M.Q0_652
import MertensNote.QRH.Num.Data.M.Q0_660
import MertensNote.QRH.Num.Data.M.Q0_664
import MertensNote.QRH.Num.Data.M.Q0_680
import MertensNote.QRH.Num.Data.M.Q0_688
import MertensNote.QRH.Num.Data.M.Q0_692
import MertensNote.QRH.Num.Data.M.Q0_704
import MertensNote.QRH.Num.Data.M.Q0_708
import MertensNote.QRH.Num.Data.M.Q0_716
import MertensNote.QRH.Num.Data.M.Q0_728
import MertensNote.QRH.Num.Data.M.Q0_736
import MertensNote.QRH.Num.Data.M.Q0_744
import MertensNote.QRH.Num.Data.M.Q0_752
import MertensNote.QRH.Num.Data.M.Q0_760
import MertensNote.QRH.Num.PieceSpecQ
import MertensNote.QRH.Num.GIntervalQ

/-!
# Set 9 of the QRH certificate: `δ = 0.0009027310473127468`, `2302585.0929940455 ≤ log x ≤ 10000000000.0`

The 151 pieces (`GBoundQ.PieceQ`), the set (`PSetQ`) and its 24 intervals (`IvQ`), with their
checks. The pairs and the bounds `S` are those of `Data/S`; the bounds for `σ̃*`, `G*(±1)` and
`G*(±λ_j)` are those of `Data/M`. Generated by `scripts/gen_qrh_g.py`.
-/

-- one kernel check at a time
set_option Elab.async false
set_option maxRecDepth 100000

namespace MertensNote.GBoundQ.Data

open MertensNote.SBound MertensNote.Fixed MertensNote.ExpSq MertensNote.QRHNum MertensNote.QRHNum.Data

def pq9_0 : PieceQ :=
  { qp := s0_22.qp, S := s0_22.S, wl := 97911983910705959212, wh := 97911983910714353071, wbl := 299098896990334965, wbh := 299098896998725439,
    b := 36893488147419103232, b' := 46116860184273879040, rJa := 203605762995254877598, rJb := 211627004066318510, rb := 4643999908365879338, r2 := 4643999908365879338 }
theorem pq9_0_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_0.pr.N pq9_0.pr.δ θ ≤ fx P pq9_0.S :=
  PieceQ.S_of hRS rfl rfl s0_22_ok
theorem pq9_0_K : pq9_0.ModelOK := fun hk ↦ absurd rfl hk

def pq9_1 : PieceQ :=
  { qp := s0_20.qp, S := s0_20.S, wl := 99665986581424320849, wh := 99665986581432715232, wbl := 437007887365085053, wbh := 437007887373476423,
    b := 46116860184273879040, b' := 55340232221128654848, rJa := 248246004597282326970, rJb := 344557902492523685, rb := 3662708805761446818, r2 := 4643999908365879338 }
theorem pq9_1_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_1.pr.N pq9_1.pr.δ θ ≤ fx P pq9_1.S :=
  PieceQ.S_of hRS rfl rfl s0_20_ok
theorem pq9_1_K : pq9_1.ModelOK := fun hk ↦ absurd rfl hk

def pq9_2 : PieceQ :=
  { qp := s0_20.qp, S := s0_20.S, wl := 99665986581424320849, wh := 99665986581432715232, wbl := 437007887365085053, wbh := 437007887373476423,
    b := 55340232221128654848, b' := 64563604257983430656, rJa := 248246004597282326970, rJb := 344557902492523685, rb := 2874905840579860862, r2 := 4643999908365879338 }
theorem pq9_2_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_2.pr.N pq9_2.pr.δ θ ≤ fx P pq9_2.S :=
  PieceQ.S_of hRS rfl rfl s0_20_ok
theorem pq9_2_K : pq9_2.ModelOK := fun hk ↦ absurd rfl hk

def pq9_3 : PieceQ :=
  { qp := s0_19.qp, S := s0_19.S, wl := 100610100826370570786, wh := 100610100826378965471, wbl := 528555334851098095, wbh := 528555334859490019,
    b := 64563604257983430656, b' := 73786976294838206464, rJa := 276180369657814374468, rJb := 442051862510126728, rb := 2249755111981907333, r2 := 4643999908365879338 }
theorem pq9_3_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_3.pr.N pq9_3.pr.δ θ ≤ fx P pq9_3.S :=
  PieceQ.S_of hRS rfl rfl s0_19_ok
theorem pq9_3_K : pq9_3.ModelOK := fun hk ↦ absurd rfl hk

def pq9_4 : PieceQ :=
  { qp := s0_19.qp, S := s0_19.S, wl := 100610100826370570786, wh := 100610100826378965471, wbl := 528555334851098095, wbh := 528555334859490019,
    b := 73786976294838206464, b' := 83010348331692982272, rJa := 276180369657814374468, rJb := 442051862510126728, rb := 1757260779268594104, r2 := 4643999908365879338 }
theorem pq9_4_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_4.pr.N pq9_4.pr.δ θ ≤ fx P pq9_4.S :=
  PieceQ.S_of hRS rfl rfl s0_19_ok
theorem pq9_4_K : pq9_4.ModelOK := fun hk ↦ absurd rfl hk

def pq9_5 : PieceQ :=
  { qp := s0_19.qp, S := s0_19.S, wl := 100610100826370570786, wh := 100610100826378965471, wbl := 528555334851098095, wbh := 528555334859490019,
    b := 83010348331692982272, b' := 92233720368547758080, rJa := 276180369657814374468, rJb := 442051862510126728, rb := 1371005931806842372, r2 := 4643999908365879338 }
theorem pq9_5_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_5.pr.N pq9_5.pr.δ θ ≤ fx P pq9_5.S :=
  PieceQ.S_of hRS rfl rfl s0_19_ok
theorem pq9_5_K : pq9_5.ModelOK := fun hk ↦ absurd rfl hk

def pq9_6 : PieceQ :=
  { qp := s0_19.qp, S := s0_19.S, wl := 100610100826370570786, wh := 100610100826378965471, wbl := 528555334851098095, wbh := 528555334859490019,
    b := 92233720368547758080, b' := 101457092405402533888, rJa := 276180369657814374468, rJb := 442051862510126728, rb := 1068902729712073072, r2 := 4643999908365879338 }
theorem pq9_6_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_6.pr.N pq9_6.pr.δ θ ≤ fx P pq9_6.S :=
  PieceQ.S_of hRS rfl rfl s0_19_ok
theorem pq9_6_K : pq9_6.ModelOK := fun hk ↦ absurd rfl hk

def pq9_7 : PieceQ :=
  { qp := s0_20.qp, S := s0_20.S, wl := 99665986581424320849, wh := 99665986581432715232, wbl := 437007887365085053, wbh := 437007887373476423,
    b := 101457092405402533888, b' := 110680464442257309696, rJa := 248246004597282326970, rJb := 344557902492523685, rb := 833012726717750091, r2 := 4643999908365879338 }
theorem pq9_7_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_7.pr.N pq9_7.pr.δ θ ≤ fx P pq9_7.S :=
  PieceQ.S_of hRS rfl rfl s0_20_ok
theorem pq9_7_K : pq9_7.ModelOK := fun hk ↦ absurd rfl hk

def pq9_8 : PieceQ :=
  { qp := s0_22.qp, S := s0_22.S, wl := 97911983910705959212, wh := 97911983910714353071, wbl := 299098896990334965, wbh := 299098896998725439,
    b := 110680464442257309696, b' := 147573952589676412928, rJa := 203605762995254877598, rJb := 211627004066318510, rb := 649011389786359321, r2 := 4643999908365879338,
    k := 1, cn := 18446744073709551616, lamn := 17507375468917286912,
    lg1 := gm0_22_one.lgs.getD 0 0, lgm1 := gm0_22_one.lgs.getD 1 0,
    lgl := gm0_22_lam.lgs.getD 0 0, lgml := gm0_22_lam.lgs.getD 1 0, sg := sig0_22.ts.sum,
    Sm := 61642456160043370371, lE := (190982488094321153143 : ℤ), i := 1, lV := (33858438937641156377 : ℤ), ly := (32894308155337413852 : ℤ), ln2 := (25572617290388534103 : ℤ),
    li := (12786308645219432876 : ℤ), la := (-22978186430166666618 : ℤ), llh := (-964130782253410875 : ℤ), lN := (101335752668547354166 : ℤ), lD := (54016419851003078803 : ℤ) }
theorem pq9_8_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_8.pr.N pq9_8.pr.δ θ ≤ fx P pq9_8.S :=
  PieceQ.S_of hRS rfl rfl s0_22_ok
theorem pq9_8_K (hRS : Inputs.PsiBoundRS62) : pq9_8.ModelOK :=
  PieceQ.modelOK_of (c := s0_22b) lemma_3_4_i_qrh_holds hRS rfl s0_22b_ok sig0_22_check rfl gm0_22_one_top
    gm0_22_one_primes gm0_22_lam_top gm0_22_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_9 : PieceQ :=
  { qp := s0_27.qp, S := s0_27.S, wl := 94144591982112927815, wh := 94144591982121320704, wbl := 116419917699002700, wbh := 116419917707392036,
    b := 147573952589676412928, b' := 184467440737095516160, rJa := 132927663617375102109, rJb := 65604553578899697, rb := 238885823542721072, r2 := 4643999908365879338,
    k := 1, cn := 18446744073709551616, lamn := 18451956449755168768,
    lg1 := gm0_27_one.lgs.getD 0 0, lgm1 := gm0_27_one.lgs.getD 1 0,
    lgl := gm0_27_lam.lgs.getD 0 0, lgml := gm0_27_lam.lgs.getD 1 0, sg := sig0_27.ts.sum,
    Sm := 70893038187938994064, lE := (212621544869199512304 : ℤ), i := 1, lV := (36102011507901558705 : ℤ), ly := (36107223147638778981 : ℤ), ln2 := (25572617290388534103 : ℤ),
    li := (12786308645219432876 : ℤ), la := (-22275078898856452394 : ℤ), llh := (5211639787551925 : ℤ), lN := (116964655784999406341 : ℤ), lD := (60149697759420768290 : ℤ) }
theorem pq9_9_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_9.pr.N pq9_9.pr.δ θ ≤ fx P pq9_9.S :=
  PieceQ.S_of hRS rfl rfl s0_27_ok
theorem pq9_9_K (hRS : Inputs.PsiBoundRS62) : pq9_9.ModelOK :=
  PieceQ.modelOK_of (c := s0_27b) lemma_3_4_i_qrh_holds hRS rfl s0_27b_ok sig0_27_check rfl gm0_27_one_top
    gm0_27_one_primes gm0_27_lam_top gm0_27_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_10 : PieceQ :=
  { qp := s0_24.qp, S := s0_24.S, wl := 96311066818447962148, wh := 96311066818456355570, wbl := 204952218645736297, wbh := 204952218654126185,
    b := 184467440737095516160, b' := 221360928884514619392, rJa := 169881654515755569182, rJb := 131545759483974854, rb := 87887555656266089, r2 := 4643999908365879338,
    k := 2, cn := 18446744073709551616, lamn := 25372676168702472192,
    lg1 := gm0_24_one.lgs.getD 0 0, lgm1 := gm0_24_one.lgs.getD 1 0,
    lgl := gm0_24_lam.lgs.getD 0 0, lgml := gm0_24_lam.lgs.getD 1 0, sg := sig0_24.ts.sum,
    Sm := 33267132306574933220, lE := (246525516452120159834 : ℤ), i := 2, lV := (34799304161595586316 : ℤ), ly := (40679848948431086677 : ℤ), ln2 := (33052128370478818082 : ℤ),
    li := (25572617290422088536 : ℤ), la := (-9977806162061665514 : ℤ), llh := (5880544786885832010 : ℤ), lN := (102891573827373627654 : ℤ), lD := (106662034615407673839 : ℤ) }
theorem pq9_10_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_10.pr.N pq9_10.pr.δ θ ≤ fx P pq9_10.S :=
  PieceQ.S_of hRS rfl rfl s0_24_ok
theorem pq9_10_K (hRS : Inputs.PsiBoundRS62) : pq9_10.ModelOK :=
  PieceQ.modelOK_of (c := s0_24b) lemma_3_4_i_qrh_holds hRS rfl s0_24b_ok sig0_24_check rfl gm0_24_one_top
    gm0_24_one_primes gm0_24_lam_top gm0_24_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_11 : PieceQ :=
  { qp := s0_29.qp, S := s0_29.S, wl := 92830565489381729831, wh := 92830565489390122426, wbl := 79898992695827924, wbh := 79898992704217036,
    b := 221360928884514619392, b' := 258254417031933722624, rJa := 114535278912091029151, rJb := 41642951279905364, rb := 32332342162427238, r2 := 4643999908365879338,
    k := 2, cn := 18446744073709551616, lamn := 28420266999649079296,
    lg1 := gm0_29_one.lgs.getD 0 0, lgm1 := gm0_29_one.lgs.getD 1 0,
    lgl := gm0_29_lam.lgs.getD 0 0, lgml := gm0_29_lam.lgs.getD 1 0, sg := sig0_29.ts.sum,
    Sm := 36799322253482946133, lE := (275401192830126990570 : ℤ), i := 2, lV := (36908351506229334020 : ℤ), ly := (44881304271460176677 : ℤ), ln2 := (33052128370478818082 : ℤ),
    li := (25572617290422088536 : ℤ), la := (-9091164023385161102 : ℤ), llh := (7972952765281174306 : ℤ), lN := (119787834932484870499 : ℤ), lD := (122555548444428941796 : ℤ) }
theorem pq9_11_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_11.pr.N pq9_11.pr.δ θ ≤ fx P pq9_11.S :=
  PieceQ.S_of hRS rfl rfl s0_29_ok
theorem pq9_11_K (hRS : Inputs.PsiBoundRS62) : pq9_11.ModelOK :=
  PieceQ.modelOK_of (c := s0_29) lemma_3_4_i_qrh_holds hRS rfl s0_29_ok sig0_29_check rfl gm0_29_one_top
    gm0_29_one_primes gm0_29_lam_top gm0_29_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_12 : PieceQ :=
  { qp := s0_34.qp, S := s0_34.S, wl := 89906735225271558190, wh := 89906735225279950200, wbl := 31212412171914268, wbh := 31212412180303075,
    b := 258254417031933722624, b' := 295147905179352825856, rJa := 82195662953359287574, rJb := 13699614658601611, rb := 11894419764261862, r2 := 4643999908365879338,
    k := 2, cn := 18446744073709551616, lamn := 30122153898211536896,
    lg1 := gm0_34_one.lgs.getD 0 0, lgm1 := gm0_34_one.lgs.getD 1 0,
    lgl := gm0_34_lam.lgs.getD 0 0, lgml := gm0_34_lam.lgs.getD 1 0, sg := sig0_34.ts.sum,
    Sm := 41204357776566504553, lE := (304021362744759360762 : ℤ), i := 2, lV := (38754784082940384305 : ℤ), ly := (47800569849446696123 : ℤ), ln2 := (33052128370478818082 : ℤ),
    li := (25572617290422088536 : ℤ), la := (-7954455726930055049 : ℤ), llh := (9045785766556643468 : ℤ), lN := (135540354629517369429 : ℤ), lD := (133793184975692692352 : ℤ) }
theorem pq9_12_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_12.pr.N pq9_12.pr.δ θ ≤ fx P pq9_12.S :=
  PieceQ.S_of hRS rfl rfl s0_34_ok
theorem pq9_12_K (hRS : Inputs.PsiBoundRS62) : pq9_12.ModelOK :=
  PieceQ.modelOK_of (c := s0_34) lemma_3_4_i_qrh_holds hRS rfl s0_34_ok sig0_34_check rfl gm0_34_one_top
    gm0_34_one_primes gm0_34_lam_top gm0_34_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_13 : PieceQ :=
  { qp := s0_40.qp, S := s0_40.S, wl := 86921262080622086678, wh := 86921262080630478180, wbl := 10113690182353184, wbh := 10113690190741857,
    b := 295147905179352825856, b' := 332041393326771929088, rJa := 58538660260159660595, rJb := 3732687738459730, rb := 4375713282462358, r2 := 4643999908365879338,
    k := 2, cn := 18446744073709551616, lamn := 32265016864992157696,
    lg1 := gm0_40_one.lgs.getD 0 0, lgm1 := gm0_40_one.lgs.getD 1 0,
    lgl := gm0_40_lam.lgs.getD 0 0, lgml := gm0_40_lam.lgs.getD 1 0, sg := sig0_40.ts.sum,
    Sm := 47482903772303167079, lE := (338713801594512017317 : ℤ), i := 2, lV := (40729102450531516243 : ℤ), ly := (51042597596235457364 : ℤ), ln2 := (33052128370478818082 : ℤ),
    li := (25572617290422088536 : ℤ), la := (-6480460209273320037 : ℤ), llh := (10313495145754272770 : ℤ), lN := (153614475524415814356 : ℤ), lD := (146406515560284139396 : ℤ) }
theorem pq9_13_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_13.pr.N pq9_13.pr.δ θ ≤ fx P pq9_13.S :=
  PieceQ.S_of hRS rfl rfl s0_40_ok
theorem pq9_13_K (hRS : Inputs.PsiBoundRS62) : pq9_13.ModelOK :=
  PieceQ.modelOK_of (c := s0_40) lemma_3_4_i_qrh_holds hRS rfl s0_40_ok sig0_40_check rfl gm0_40_one_top
    gm0_40_one_primes gm0_40_lam_top gm0_40_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_14 : PieceQ :=
  { qp := s0_45.qp, S := s0_45.S, wl := 84758939708308619032, wh := 84758939708317010215, wbl := 3955451074344916, wbh := 3955451082733551,
    b := 332041393326771929088, b' := 368934881474191032320, rJa := 45760104686021049612, rJb := 1288941934519868, rb := 1609734996237604, r2 := 4643999908365879338,
    k := 2, cn := 18446744073709551616, lamn := 33152465638366507008,
    lg1 := gm0_45_one.lgs.getD 0 0, lgm1 := gm0_45_one.lgs.getD 1 0,
    lgl := gm0_45_lam.lgs.getD 0 0, lgml := gm0_45_lam.lgs.getD 1 0, sg := sig0_45.ts.sum,
    Sm := 53642543583879304401, lE := (368112403067757954994 : ℤ), i := 2, lV := (42235299315959578518 : ℤ), ly := (53049319524161227125 : ℤ), ln2 := (33052128370478818082 : ℤ),
    li := (25572617290422088536 : ℤ), la := (-5247432254195296759 : ℤ), llh := (10814020208251980257 : ℤ), lN := (168428874123051274053 : ℤ), lD := (154267162315891615337 : ℤ) }
theorem pq9_14_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_14.pr.N pq9_14.pr.δ θ ≤ fx P pq9_14.S :=
  PieceQ.S_of hRS rfl rfl s0_45_ok
theorem pq9_14_K (hRS : Inputs.PsiBoundRS62) : pq9_14.ModelOK :=
  PieceQ.modelOK_of (c := s0_45) lemma_3_4_i_qrh_holds hRS rfl s0_45_ok sig0_45_check rfl gm0_45_one_top
    gm0_45_one_primes gm0_45_lam_top gm0_45_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_15 : PieceQ :=
  { qp := s0_49.qp, S := s0_49.S, wl := 83196366916801726387, wh := 83196366916810117360, wbl := 1866631179783870, wbh := 1866631188172492,
    b := 368934881474191032320, b' := 405828369621610135552, rJa := 38290239959601201435, rJb := 556166295039713, rb := 592188412799612, r2 := 4643999908365879338,
    k := 2, cn := 18446744073709551616, lamn := 34325815910240833536,
    lg1 := gm0_49_one.lgs.getD 0 0, lgm1 := gm0_49_one.lgs.getD 1 0,
    lgl := gm0_49_lam.lgs.getD 0 0, lgml := gm0_49_lam.lgs.getD 1 0, sg := sig0_49.ts.sum,
    Sm := 59209505115050626123, lE := (392105370767887135427 : ℤ), i := 2, lV := (43375450066709563032 : ℤ), ly := (54831059644539199585 : ℤ), ln2 := (33052128370478818082 : ℤ),
    li := (25572617290422088536 : ℤ), la := (-4284681327142486473 : ℤ), llh := (11455609577879968202 : ℤ), lN := (180326413796229151210 : ℤ), lD := (161273352532708210610 : ℤ) }
theorem pq9_15_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_15.pr.N pq9_15.pr.δ θ ≤ fx P pq9_15.S :=
  PieceQ.S_of hRS rfl rfl s0_49_ok
theorem pq9_15_K (hRS : Inputs.PsiBoundRS62) : pq9_15.ModelOK :=
  PieceQ.modelOK_of (c := s0_49) lemma_3_4_i_qrh_holds hRS rfl s0_49_ok sig0_49_check rfl gm0_49_one_top
    gm0_49_one_primes gm0_49_lam_top gm0_49_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_16 : PieceQ :=
  { qp := s0_41.qp, S := s0_41.S, wl := 86467842160778871582, wh := 86467842160787263014, wbl := 8382258258843906, wbh := 8382258267232569,
    b := 405828369621610135552, b' := 442721857769029238784, rJa := 55594140821314801955, rJb := 3013747076293672, rb := 217853942465991, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 41807796793826385920,
    lg1 := gm0_41_one.lgs.getD 0 0, lgm1 := gm0_41_one.lgs.getD 1 0,
    lgl := gm0_41_lam.lgs.getD 0 0, lgml := gm0_41_lam.lgs.getD 1 0, sg := sig0_41.ts.sum,
    Sm := 17428996877934745357, lE := (423047052896891157465 : ℤ), i := 3, lV := (41038880870947137684 : ℤ), ly := (56131914017777616325 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (1247127248735692021 : ℤ), llh := (15093033146880810290 : ℤ), lN := (152940799764418844081 : ℤ), lD := (216675827270095629602 : ℤ) }
theorem pq9_16_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_16.pr.N pq9_16.pr.δ θ ≤ fx P pq9_16.S :=
  PieceQ.S_of hRS rfl rfl s0_41_ok
theorem pq9_16_K (hRS : Inputs.PsiBoundRS62) : pq9_16.ModelOK :=
  PieceQ.modelOK_of (c := s0_41) lemma_3_4_i_qrh_holds hRS rfl s0_41_ok sig0_41_check rfl gm0_41_one_top
    gm0_41_one_primes gm0_41_lam_top gm0_41_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_17 : PieceQ :=
  { qp := s0_46.qp, S := s0_46.S, wl := 84355578434695805302, wh := 84355578434704196429, wbl := 3278383980333430, wbh := 3278383988722061,
    b := 442721857769029238784, b' := 479615345916448342016, rJa := 43703510705579314283, rJb := 1043864420745778, rb := 80143986616219, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 43793118463236898816,
    lg1 := gm0_46_one.lgs.getD 0 0, lgm1 := gm0_46_one.lgs.getD 1 0,
    lgl := gm0_46_lam.lgs.getD 0 0, lgml := gm0_46_lam.lgs.getD 1 0, sg := sig0_46.ts.sum,
    Sm := 18440185463577591415, lE := (460509390518782903355 : ℤ), i := 3, lV := (42525011262549070140 : ℤ), ly := (58473859776657393692 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (2475273091227787902 : ℤ), llh := (15948848514158655201 : ℤ), lN := (168820243639842234691 : ℤ), lD := (230448735996045047775 : ℤ) }
theorem pq9_17_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_17.pr.N pq9_17.pr.δ θ ≤ fx P pq9_17.S :=
  PieceQ.S_of hRS rfl rfl s0_46_ok
theorem pq9_17_K (hRS : Inputs.PsiBoundRS62) : pq9_17.ModelOK :=
  PieceQ.modelOK_of (c := s0_46) lemma_3_4_i_qrh_holds hRS rfl s0_46_ok sig0_46_check rfl gm0_46_one_top
    gm0_46_one_primes gm0_46_lam_top gm0_46_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_18 : PieceQ :=
  { qp := s0_50.qp, S := s0_50.S, wl := 82825770425788672647, wh := 82825770425797063573, wbl := 1547128999273637, wbh := 1547129007662256,
    b := 479615345916448342016, b' := 516508834063867445248, rJa := 36704326952618777743, rJb := 451303742412265, rb := 29483325009868, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 45070621800918745088,
    lg1 := gm0_50_one.lgs.getD 0 0, lgm1 := gm0_50_one.lgs.getD 1 0,
    lgl := gm0_50_lam.lgs.getD 0 0, lgml := gm0_50_lam.lgs.getD 1 0, sg := sig0_50.ts.sum,
    Sm := 19722845710688160885, lE := (490984153519502757552 : ℤ), i := 3, lV := (43653493037013118894 : ℤ), ly := (60132758134797470983 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (3430900753360806968 : ℤ), llh := (16479265097834683738 : ℤ), lN := (181414128879272569859 : ℤ), lD := (240242969059460901270 : ℤ) }
theorem pq9_18_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_18.pr.N pq9_18.pr.δ θ ≤ fx P pq9_18.S :=
  PieceQ.S_of hRS rfl rfl s0_50_ok
theorem pq9_18_K (hRS : Inputs.PsiBoundRS62) : pq9_18.ModelOK :=
  PieceQ.modelOK_of (c := s0_50) lemma_3_4_i_qrh_holds hRS rfl s0_50_ok sig0_50_check rfl gm0_50_one_top
    gm0_50_one_primes gm0_50_lam_top gm0_50_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_19 : PieceQ :=
  { qp := s0_54.qp, S := s0_54.S, wl := 81414399735234408976, wh := 81414399735242799731, wbl := 730136392218742, wbh := 730136400607356,
    b := 516508834063867445248, b' := 553402322211286548480, rJa := 31239409456216426202, rJb := 196498526975876, rb := 10846309128520, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 46106785944813166592,
    lg1 := gm0_54_one.lgs.getD 0 0, lgm1 := gm0_54_one.lgs.getD 1 0,
    lgl := gm0_54_lam.lgs.getD 0 0, lgml := gm0_54_lam.lgs.getD 1 0, sg := sig0_54.ts.sum,
    Sm := 21519794505655458172, lE := (521984569973270886090 : ℤ), i := 3, lV := (44742384528598250932 : ℤ), ly := (61640935020566840932 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (4353660774662524806 : ℤ), llh := (16898550492018921649 : ℤ), lN := (194073155760082508344 : ℤ), lD := (249169990594636702528 : ℤ) }
theorem pq9_19_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_19.pr.N pq9_19.pr.δ θ ≤ fx P pq9_19.S :=
  PieceQ.S_of hRS rfl rfl s0_54_ok
theorem pq9_19_K (hRS : Inputs.PsiBoundRS62) : pq9_19.ModelOK :=
  PieceQ.modelOK_of (c := s0_54) lemma_3_4_i_qrh_holds hRS rfl s0_54_ok sig0_54_check rfl gm0_54_one_top
    gm0_54_one_primes gm0_54_lam_top gm0_54_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_20 : PieceQ :=
  { qp := s0_59.qp, S := s0_59.S, wl := 79791263539652715528, wh := 79791263539661106102, wbl := 285599615294747, wbh := 285599623683359,
    b := 553402322211286548480, b' := 590295810358705651712, rJa := 25946457430476754064, rJb := 70079507164246, rb := 3990134140975, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 47372335641543335936,
    lg1 := gm0_59_one.lgs.getD 0 0, lgm1 := gm0_59_one.lgs.getD 1 0,
    lgl := gm0_59_lam.lgs.getD 0 0, lgml := gm0_59_lam.lgs.getD 1 0, sg := sig0_59.ts.sum,
    Sm := 24661202053077828518, lE := (561577485751214071427 : ℤ), i := 3, lV := (46063565340205173617 : ℤ), ly := (63461621976765696405 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (5454941956153350721 : ℤ), llh := (17398056636610854438 : ℤ), lN := (210195695285765017816 : ℤ), lD := (259970874404654153926 : ℤ) }
theorem pq9_20_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_20.pr.N pq9_20.pr.δ θ ≤ fx P pq9_20.S :=
  PieceQ.S_of hRS rfl rfl s0_59_ok
theorem pq9_20_K (hRS : Inputs.PsiBoundRS62) : pq9_20.ModelOK :=
  PieceQ.modelOK_of (c := s0_59) lemma_3_4_i_qrh_holds hRS rfl s0_59_ok sig0_59_check rfl gm0_59_one_top
    gm0_59_one_primes gm0_59_lam_top gm0_59_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_21 : PieceQ :=
  { qp := s0_63.qp, S := s0_63.S, wl := 78589514378031246351, wh := 78589514378039636802, wbl := 134785422125214, wbh := 134785430513825,
    b := 590295810358705651712, b' := 627189298506124754944, rJa := 22610391151022824387, rJb := 30891670201777, rb := 1467888317983, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 48419325242399948800,
    lg1 := gm0_63_one.lgs.getD 0 0, lgm1 := gm0_63_one.lgs.getD 1 0,
    lgl := gm0_63_lam.lgs.getD 0 0, lgml := gm0_63_lam.lgs.getD 1 0, sg := sig0_63.ts.sum,
    Sm := 28052288178487825959, lE := (593996827629380865302 : ℤ), i := 3, lV := (47098231478732046592 : ℤ), ly := (64899544895044471629 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (6292278277545097779 : ℤ), llh := (17801313416362756687 : ℤ), lN := (223480956994348120999 : ℤ), lD := (268516797391248575444 : ℤ) }
theorem pq9_21_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_21.pr.N pq9_21.pr.δ θ ≤ fx P pq9_21.S :=
  PieceQ.S_of hRS rfl rfl s0_63_ok
theorem pq9_21_K (hRS : Inputs.PsiBoundRS62) : pq9_21.ModelOK :=
  PieceQ.modelOK_of (c := s0_63) lemma_3_4_i_qrh_holds hRS rfl s0_63_ok sig0_63_check rfl gm0_63_one_top
    gm0_63_one_primes gm0_63_lam_top gm0_63_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_22 : PieceQ :=
  { qp := s0_66.qp, S := s0_66.S, wl := 77737601073461688253, wh := 77737601073470078621, wbl := 76746317371684, wbh := 76746325760294,
    b := 627189298506124754944, b' := 664082786653543858176, rJa := 20506717312020853410, rJb := 16760273499415, rb := 540005934123, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 48557610898337300480,
    lg1 := gm0_66_one.lgs.getD 0 0, lgm1 := gm0_66_one.lgs.getD 1 0,
    lgl := gm0_66_lam.lgs.getD 0 0, lgml := gm0_66_lam.lgs.getD 1 0, sg := sig0_66.ts.sum,
    Sm := 31197435115772440997, lE := (618771271042471359177 : ℤ), i := 3, lV := (47865310490874065722 : ℤ), ly := (65719232742537472584 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (6894666340727206502 : ℤ), llh := (17853922251713738512 : ℤ), lN := (233744280811990094889 : ℤ), lD := (273393758965839357832 : ℤ) }
theorem pq9_22_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_22.pr.N pq9_22.pr.δ θ ≤ fx P pq9_22.S :=
  PieceQ.S_of hRS rfl rfl s0_66_ok
theorem pq9_22_K (hRS : Inputs.PsiBoundRS62) : pq9_22.ModelOK :=
  PieceQ.modelOK_of (c := s0_66) lemma_3_4_i_qrh_holds hRS rfl s0_66_ok sig0_66_check rfl gm0_66_one_top
    gm0_66_one_primes gm0_66_lam_top gm0_66_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_23 : PieceQ :=
  { qp := s0_67.qp, S := s0_67.S, wl := 77462277547768199777, wh := 77462277547776590118, wbl := 63610551017940, wbh := 63610559406551,
    b := 664082786653543858176, b' := 700976274800962961408, rJa := 19869264653894380016, rJb := 13676643279849, rb := 198657081276, r2 := 4643999908365879338,
    k := 3, cn := 18446744073709551616, lamn := 48837005610630701056,
    lg1 := gm0_67_one.lgs.getD 0 0, lgm1 := gm0_67_one.lgs.getD 1 0,
    lgl := gm0_67_lam.lgs.getD 0 0, lgml := gm0_67_lam.lgs.getD 1 0, sg := sig0_67.ts.sum,
    Sm := 32369830763276079959, lE := (627128454060259306276 : ℤ), i := 3, lV := (48119724403031508238 : ℤ), ly := (66079482830776801861 : ℤ), ln2 := (38358925935591189763 : ℤ),
    li := (33052128370512372515 : ℤ), la := (7090618677146274093 : ℤ), llh := (17959758427795625272 : ℤ), lN := (237231199585798524794 : ℤ), lD := (275538287360990621945 : ℤ) }
theorem pq9_23_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_23.pr.N pq9_23.pr.δ θ ≤ fx P pq9_23.S :=
  PieceQ.S_of hRS rfl rfl s0_67_ok
theorem pq9_23_K (hRS : Inputs.PsiBoundRS62) : pq9_23.ModelOK :=
  PieceQ.modelOK_of (c := s0_67) lemma_3_4_i_qrh_holds hRS rfl s0_67_ok sig0_67_check rfl gm0_67_one_top
    gm0_67_one_primes gm0_67_lam_top gm0_67_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_24 : PieceQ :=
  { qp := s0_62.qp, S := s0_62.S, wl := 78882591917301455531, wh := 78882591917309846011, wbl := 162619073052117, wbh := 162619081440728,
    b := 700976274800962961408, b' := 737869762948382064640, rJa := 23382488336699070280, rJb := 37895880361984, rb := 73081856046, r2 := 4643999908365879338,
    k := 4, cn := 18446744073709551616, lamn := 57654240572559548416,
    lg1 := gm0_62_one.lgs.getD 0 0, lgm1 := gm0_62_one.lgs.getD 1 0,
    lgl := gm0_62_lam.lgs.getD 0 0, lgml := gm0_62_lam.lgs.getD 1 0, sg := sig0_62.ts.sum,
    Sm := 9547063004809196011, lE := (702541581828835445289 : ℤ), i := 4, lV := (46840974455153845228 : ℤ), ly := (67862439790379495637 : ℤ), ln2 := (42475197918383091803 : ℤ),
    li := (38358925935624744196 : ℤ), la := (11393409138866158886 : ℤ), llh := (21021465335275982058 : ℤ), lN := (218006290923416604040 : ℤ), lD := (347938633690211264577 : ℤ) }
theorem pq9_24_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_24.pr.N pq9_24.pr.δ θ ≤ fx P pq9_24.S :=
  PieceQ.S_of hRS rfl rfl s0_62_ok
theorem pq9_24_K (hRS : Inputs.PsiBoundRS62) : pq9_24.ModelOK :=
  PieceQ.modelOK_of (c := s0_62) lemma_3_4_i_qrh_holds hRS rfl s0_62_ok sig0_62_check rfl gm0_62_one_top
    gm0_62_one_primes gm0_62_lam_top gm0_62_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_25 : PieceQ :=
  { qp := s0_67.qp, S := s0_67.S, wl := 77462277547768199777, wh := 77462277547776590118, wbl := 63610551017940, wbh := 63610559406551,
    b := 737869762948382064640, b' := 811656739243220271104, rJa := 19869264653894380016, rJb := 13676643279849, rb := 26885312364, r2 := 4643999908365879338,
    k := 4, cn := 18446744073709551616, lamn := 59635852079551021056,
    lg1 := gm0_67_one.lgs.getD 0 0, lgm1 := gm0_67_one.lgs.getD 1 0,
    lgl := gm0_67_lam.lgs.getD 4 0, lgml := gm0_67_lam.lgs.getD 5 0, sg := sig0_67.ts.sum,
    Sm := 9621003648027892648, lE := (752220217248168764086 : ℤ), i := 4, lV := (48119724403031508238 : ℤ), ly := (69764563087299338536 : ℤ), ln2 := (42475197918383091803 : ℤ),
    li := (38358925935624744196 : ℤ), la := (12397416242258645774 : ℤ), llh := (21644838684318161948 : ℤ), lN := (235802098593052067521 : ℤ), lD := (363032610705938486052 : ℤ) }
theorem pq9_25_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_25.pr.N pq9_25.pr.δ θ ≤ fx P pq9_25.S :=
  PieceQ.S_of hRS rfl rfl s0_67_ok
theorem pq9_25_K (hRS : Inputs.PsiBoundRS62) : pq9_25.ModelOK :=
  PieceQ.modelOK_of (c := s0_67) lemma_3_4_i_qrh_holds hRS rfl s0_67_ok sig0_67_check rfl gm0_67_one_top
    gm0_67_one_primes gm0_67_lam_top gm0_67_lam_primes (t := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_26 : PieceQ :=
  { qp := s0_67.qp, S := s0_67.S, wl := 77462277547768199777, wh := 77462277547776590118, wbl := 63610551017940, wbh := 63610559406551,
    b := 811656739243220271104, b' := 892822413167542403072, rJa := 19869264653894380016, rJb := 13676643279849, rb := 3638531366, r2 := 4643999908365879338,
    k := 4, cn := 18446744073709551616, lamn := 60059331194164846592,
    lg1 := gm0_67_one.lgs.getD 0 0, lgm1 := gm0_67_one.lgs.getD 1 0,
    lgl := gm0_67_lam.lgs.getD 6 0, lgml := gm0_67_lam.lgs.getD 7 0, sg := sig0_67.ts.sum,
    Sm := 9620099509399755648, lE := (752227185239888302398 : ℤ), i := 4, lV := (48119724403031508238 : ℤ), ly := (69895092039738167771 : ℤ), ln2 := (42475197918383091803 : ℤ),
    li := (38358925935624744196 : ℤ), la := (12397416242258645774 : ℤ), llh := (21775367636756991183 : ℤ), lN := (235802098593052067521 : ℤ), lD := (364069296604532911154 : ℤ) }
theorem pq9_26_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_26.pr.N pq9_26.pr.δ θ ≤ fx P pq9_26.S :=
  PieceQ.S_of hRS rfl rfl s0_67_ok
theorem pq9_26_K (hRS : Inputs.PsiBoundRS62) : pq9_26.ModelOK :=
  PieceQ.modelOK_of (c := s0_67) lemma_3_4_i_qrh_holds hRS rfl s0_67_ok sig0_67_check rfl gm0_67_one_top
    gm0_67_one_primes gm0_67_lam_top gm0_67_lam_primes (t := 6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_27 : PieceQ :=
  { qp := s0_67.qp, S := s0_67.S, wl := 77462277547768199777, wh := 77462277547776590118, wbl := 63610551017940, wbh := 63610559406551,
    b := 892822413167542403072, b' := 982104654484296695808, rJa := 19869264653894380016, rJb := 13676643279849, rb := 403160769, r2 := 4643999908365879338,
    k := 5, cn := 18446744073709551616, lamn := 64747648127035949056,
    lg1 := gm0_67_one.lgs.getD 0 0, lgm1 := gm0_67_one.lgs.getD 1 0,
    lgl := gm0_67_lam.lgs.getD 10 0, lgml := gm0_67_lam.lgs.getD 11 0, sg := sig0_67.ts.sum,
    Sm := 8151908782758550055, lE := (880133899318577468883 : ℤ), i := 5, lV := (48119724403031508238 : ℤ), ly := (71281631425107425631 : ℤ), ln2 := (45838437015681473742 : ℤ),
    li := (42475197918416646236 : ℤ), la := (16513688225050547814 : ℤ), llh := (23161907022126249042 : ℤ), lN := (232474641639512817558 : ℤ), lD := (434923284209537619828 : ℤ) }
theorem pq9_27_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_27.pr.N pq9_27.pr.δ θ ≤ fx P pq9_27.S :=
  PieceQ.S_of hRS rfl rfl s0_67_ok
theorem pq9_27_K (hRS : Inputs.PsiBoundRS62) : pq9_27.ModelOK :=
  PieceQ.modelOK_of (c := s0_67) lemma_3_4_i_qrh_holds hRS rfl s0_67_ok sig0_67_check rfl gm0_67_one_top
    gm0_67_one_primes gm0_67_lam_top gm0_67_lam_primes (t := 10) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_28 : PieceQ :=
  { qp := s0_67.qp, S := s0_67.S, wl := 77462277547768199777, wh := 77462277547776590118, wbl := 63610551017940, wbh := 63610559406551,
    b := 982104654484296695808, b' := 1080315119932726444032, rJa := 19869264653894380016, rJb := 13676643279849, rb := 35849710, r2 := 4643999908365879338,
    k := 5, cn := 36893488147419103232, lamn := 54710093393095311360,
    lg1 := gm0_67_one.lgs.getD 0 0, lgm1 := gm0_67_one.lgs.getD 1 0,
    lgl := gm0_67_lam.lgs.getD 2 0, lgml := gm0_67_lam.lgs.getD 3 0, sg := sig0_67.ts.sum,
    Sm := 6875576861994171711, lE := (895685166188719403108 : ℤ), i := 5, lV := (49430442251738513505 : ℤ), ly := (69485010685107728480 : ℤ), ln2 := (45838437015681473742 : ℤ),
    li := (42475197918416646236 : ℤ), la := (16513688225050547814 : ℤ), llh := (20054568433419546624 : ℤ), lN := (252661154414335341814 : ℤ), lD := (417115841895389012694 : ℤ) }
theorem pq9_28_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_28.pr.N pq9_28.pr.δ θ ≤ fx P pq9_28.S :=
  PieceQ.S_of hRS rfl rfl s0_67_ok
theorem pq9_28_K (hRS : Inputs.PsiBoundRS62) : pq9_28.ModelOK :=
  PieceQ.modelOK_of (c := s0_67) lemma_3_4_i_qrh_holds hRS rfl s0_67_ok sig0_67_check rfl gm0_67_one_top
    gm0_67_one_primes gm0_67_lam_top gm0_67_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_29 : PieceQ :=
  { qp := s0_67.qp, S := s0_67.S, wl := 77462277547768199777, wh := 77462277547776590118, wbl := 63610551017940, wbh := 63610559406551,
    b := 1080315119932726444032, b' := 1188346631925999075328, rJa := 19869264653894380016, rJb := 13676643279849, rb := 2502616, r2 := 4643999908365879338,
    k := 6, cn := 36893488147419103232, lamn := 62282417269217296384,
    lg1 := gm0_67_one.lgs.getD 0 0, lgm1 := gm0_67_one.lgs.getD 1 0,
    lgl := gm0_67_lam.lgs.getD 8 0, lgml := gm0_67_lam.lgs.getD 9 0, sg := sig0_67.ts.sum,
    Sm := 6049449118139832027, lE := (1026298836956833240755 : ℤ), i := 6, lV := (49430442251738513505 : ℤ), ly := (71876279533296882510 : ℤ), ln2 := (48682015155243249394 : ℤ),
    li := (45838437015715028175 : ℤ), la := (19876927322348929753 : ℤ), llh := (22445837281608700655 : ℤ), lN := (248151676656287333048 : ℤ), lD := (494830955608518339098 : ℤ) }
theorem pq9_29_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_29.pr.N pq9_29.pr.δ θ ≤ fx P pq9_29.S :=
  PieceQ.S_of hRS rfl rfl s0_67_ok
theorem pq9_29_K (hRS : Inputs.PsiBoundRS62) : pq9_29.ModelOK :=
  PieceQ.modelOK_of (c := s0_67) lemma_3_4_i_qrh_holds hRS rfl s0_67_ok sig0_67_check rfl gm0_67_one_top
    gm0_67_one_primes gm0_67_lam_top gm0_67_lam_primes (t := 8) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_30 : PieceQ :=
  { qp := s0_82.qp, S := s0_82.S, wl := 73766679893942154472, wh := 73766679893950544499, wbl := 3807190269297, wbh := 3807198657907,
    b := 1188346631925999075328, b' := 1307181295118599061504, rJa := 12993213749483456057, rJb := 664309158424, rb := 133875, r2 := 4643999908365879338,
    k := 4, cn := 18446744073709551616, lamn := 63259476238880555008,
    lg1 := gm0_82_one.lgs.getD 0 0, lgm1 := gm0_82_one.lgs.getD 1 0,
    lgl := gm0_82_lam.lgs.getD 2 0, lgml := gm0_82_lam.lgs.getD 3 0, sg := sig0_82.ts.sum,
    Sm := 12536211490334921761, lE := (909916972617506353114 : ℤ), i := 4, lV := (52007919025321678609 : ℤ), ly := (74740894252135413643 : ℤ), ln2 := (42475197918383091803 : ℤ),
    li := (38358925935624744196 : ℤ), la := (15060266181282921294 : ℤ), llh := (22732975226864066684 : ℤ), lN := (296123701591501084850 : ℤ), lD := (402619429015027689435 : ℤ) }
theorem pq9_30_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_30.pr.N pq9_30.pr.δ θ ≤ fx P pq9_30.S :=
  PieceQ.S_of hRS rfl rfl s0_82_ok
theorem pq9_30_K (hRS : Inputs.PsiBoundRS62) : pq9_30.ModelOK :=
  PieceQ.modelOK_of (c := s0_82) lemma_3_4_i_qrh_holds hRS rfl s0_82_ok sig0_82_check rfl gm0_82_one_top
    gm0_82_one_primes gm0_82_lam_top gm0_82_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_31 : PieceQ :=
  { qp := s0_82.qp, S := s0_82.S, wl := 73766679893942154472, wh := 73766679893950544499, wbl := 3807190269297, wbh := 3807198657907,
    b := 1307181295118599061504, b' := 1437899424630459072512, rJa := 12993213749483456057, rJb := 664309158424, rb := 5346, r2 := 4643999908365879338,
    k := 4, cn := 18446744073709551616, lamn := 63532300628896169984,
    lg1 := gm0_82_one.lgs.getD 0 0, lgm1 := gm0_82_one.lgs.getD 1 0,
    lgl := gm0_82_lam.lgs.getD 4 0, lgml := gm0_82_lam.lgs.getD 5 0, sg := sig0_82.ts.sum,
    Sm := 12535919251413617350, lE := (909919609383076852929 : ℤ), i := 4, lV := (52007919025321678609 : ℤ), ly := (74820279991356949847 : ℤ), ln2 := (42475197918383091803 : ℤ),
    li := (38358925935624744196 : ℤ), la := (15060266181282921294 : ℤ), llh := (22812360966085602888 : ℤ), lN := (296123701591501084850 : ℤ), lD := (403251833839326040433 : ℤ) }
theorem pq9_31_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_31.pr.N pq9_31.pr.δ θ ≤ fx P pq9_31.S :=
  PieceQ.S_of hRS rfl rfl s0_82_ok
theorem pq9_31_K (hRS : Inputs.PsiBoundRS62) : pq9_31.ModelOK :=
  PieceQ.modelOK_of (c := s0_82) lemma_3_4_i_qrh_holds hRS rfl s0_82_ok sig0_82_check rfl gm0_82_one_top
    gm0_82_one_primes gm0_82_lam_top gm0_82_lam_primes (t := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_32 : PieceQ :=
  { qp := s0_82.qp, S := s0_82.S, wl := 73766679893942154472, wh := 73766679893950544499, wbl := 3807190269297, wbh := 3807198657907,
    b := 1437899424630459072512, b' := 1581689367093505163264, rJa := 12993213749483456057, rJb := 664309158424, rb := 157, r2 := 4643999908365879338,
    k := 5, cn := 36893488147419103232, lamn := 56734159202438242304,
    lg1 := gm0_82_one.lgs.getD 0 0, lgm1 := gm0_82_one.lgs.getD 1 0,
    lgl := gm0_82_lam.lgs.getD 0 0, lgml := gm0_82_lam.lgs.getD 1 0, sg := sig0_82.ts.sum,
    Sm := 7932212364754233780, lE := (1083137519942606764647 : ℤ), i := 5, lV := (53076601341188399018 : ℤ), ly := (73801308060395557439 : ℤ), ln2 := (45838437015681473742 : ℤ),
    li := (42475197918416646236 : ℤ), la := (19176538164074823335 : ℤ), llh := (20724706719257490070 : ℤ), lN := (314098519720009913529 : ℤ), lD := (459943927738752831792 : ℤ) }
theorem pq9_32_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_32.pr.N pq9_32.pr.δ θ ≤ fx P pq9_32.S :=
  PieceQ.S_of hRS rfl rfl s0_82_ok
theorem pq9_32_K (hRS : Inputs.PsiBoundRS62) : pq9_32.ModelOK :=
  PieceQ.modelOK_of (c := s0_82) lemma_3_4_i_qrh_holds hRS rfl s0_82_ok sig0_82_check rfl gm0_82_one_top
    gm0_82_one_primes gm0_82_lam_top gm0_82_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_33 : PieceQ :=
  { qp := s0_97.qp, S := s0_97.S, wl := 70698897651780258926, wh := 70698897651788648736, wbl := 227862890405, wbh := 227871279015,
    b := 1581689367093505163264, b' := 1739858303802855915520, rJa := 9120013913244970500, rJb := 33452685265, rb := 6, r2 := 4643999908365879338,
    k := 5, cn := 18446744073709551616, lamn := 64573869159062028288,
    lg1 := gm0_97_one.lgs.getD 0 0, lgm1 := gm0_97_one.lgs.getD 1 0,
    lgl := gm0_97_lam.lgs.getD 0 0, lgml := gm0_97_lam.lgs.getD 1 0, sg := sig0_97.ts.sum,
    Sm := 7770369245544466563, lE := (1262029546374358005179 : ℤ), i := 5, lV := (55970871579909609733 : ℤ), ly := (79083202040491353974 : ℤ), ln2 := (45838437015681473742 : ℤ),
    li := (42475197918416646236 : ℤ), la := (21378611279971476418 : ℤ), llh := (23112330460632075891 : ℤ), lN := (370433268743885243804 : ℤ), lD := (512519068218091389552 : ℤ) }
theorem pq9_33_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_33.pr.N pq9_33.pr.δ θ ≤ fx P pq9_33.S :=
  PieceQ.S_of hRS rfl rfl s0_97_ok
theorem pq9_33_K (hRS : Inputs.PsiBoundRS62) : pq9_33.ModelOK :=
  PieceQ.modelOK_of (c := s0_97) lemma_3_4_i_qrh_holds hRS rfl s0_97_ok sig0_97_check rfl gm0_97_one_top
    gm0_97_one_primes gm0_97_lam_top gm0_97_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_34 : PieceQ :=
  { qp := s0_108.qp, S := s0_108.S, wl := 68740152656886835002, wh := 68740152656895224691, wbl := 28894025113, wbh := 28902413723,
    b := 1739858303802855915520, b' := 1913844134183141638144, rJa := 7269903999843237317, rJb := 3800277440, rb := 3, r2 := 4643999908365879338,
    k := 5, cn := 18446744073709551616, lamn := 69166368670347206656,
    lg1 := gm0_108_one.lgs.getD 0 0, lgm1 := gm0_108_one.lgs.getD 1 0,
    lgl := gm0_108_lam.lgs.getD 0 0, lgml := gm0_108_lam.lgs.getD 1 0, sg := sig0_108.ts.sum,
    Sm := 11109368651730024201, lE := (1420869305236930668436 : ℤ), i := 5, lV := (58960012859721451019 : ℤ), ly := (83339725319392127293 : ℤ), ln2 := (45838437015681473742 : ℤ),
    li := (42475197918416646236 : ℤ), la := (22750751721887062073 : ℤ), llh := (24379712459721007924 : ℤ), lN := (438033611597395179815 : ℤ), lD := (554967975402374246120 : ℤ) }
theorem pq9_34_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_34.pr.N pq9_34.pr.δ θ ≤ fx P pq9_34.S :=
  PieceQ.S_of hRS rfl rfl s0_108_ok
theorem pq9_34_K (hRS : Inputs.PsiBoundRS62) : pq9_34.ModelOK :=
  PieceQ.modelOK_of (c := s0_108) lemma_3_4_i_qrh_holds hRS rfl s0_108_ok sig0_108_check rfl gm0_108_one_top
    gm0_108_one_primes gm0_108_lam_top gm0_108_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_35 : PieceQ :=
  { qp := s0_110.qp, S := s0_110.S, wl := 68405816835864954612, wh := 68405816835873344363, wbl := 19848279328, wbh := 19856667938,
    b := 1913844134183141638144, b' := 2105228547601455906816, rJa := 6993503737718746750, rJb := 2562152020, rb := 3, r2 := 4643999908365879338,
    k := 5, cn := 18446744073709551616, lamn := 69757227099100626944,
    lg1 := gm0_110_one.lgs.getD 0 0, lgm1 := gm0_110_one.lgs.getD 1 0,
    lgl := gm0_110_lam.lgs.getD 0 0, lgml := gm0_110_lam.lgs.getD 1 0, sg := sig0_110.ts.sum,
    Sm := 12953468292717521759, lE := (1451184846108643672991 : ℤ), i := 5, lV := (59512947767118344011 : ℤ), ly := (84049573526926848135 : ℤ), ln2 := (45838437015681473742 : ℤ),
    li := (42475197918416646236 : ℤ), la := (22981025665270293940 : ℤ), llh := (24536625759858835773 : ℤ), lN := (451760004497541215904 : ℤ), lD := (562051776446098603650 : ℤ) }
theorem pq9_35_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_35.pr.N pq9_35.pr.δ θ ≤ fx P pq9_35.S :=
  PieceQ.S_of hRS rfl rfl s0_110_ok
theorem pq9_35_K (hRS : Inputs.PsiBoundRS62) : pq9_35.ModelOK :=
  PieceQ.modelOK_of (c := s0_110) lemma_3_4_i_qrh_holds hRS rfl s0_110_ok sig0_110_check rfl gm0_110_one_top
    gm0_110_one_primes gm0_110_lam_top gm0_110_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_36 : PieceQ :=
  { qp := s0_110.qp, S := s0_110.S, wl := 68405816835864954612, wh := 68405816835873344363, wbl := 19848279328, wbh := 19856667938,
    b := 2105228547601455906816, b' := 2315751402361601654784, rJa := 6993503737718746750, rJb := 2562152020, rb := 3, r2 := 4643999908365879338,
    k := 6, cn := 18446744073709551616, lamn := 79246204147436879872,
    lg1 := gm0_110_one.lgs.getD 0 0, lgm1 := gm0_110_one.lgs.getD 1 0,
    lgl := gm0_110_lam.lgs.getD 2 0, lgml := gm0_110_lam.lgs.getD 3 0, sg := sig0_110.ts.sum,
    Sm := 6757569766589584939, lE := (1654272784276255560108 : ℤ), i := 6, lV := (59512947767118344011 : ℤ), ly := (86402243314827636477 : ℤ), ln2 := (48682015155243249394 : ℤ),
    li := (45838437015715028175 : ℤ), la := (26344264762568675879 : ℤ), llh := (26889295547759624115 : ℤ), lN := (451701944122259153405 : ℤ), lD := (668336346877827112893 : ℤ) }
theorem pq9_36_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_36.pr.N pq9_36.pr.δ θ ≤ fx P pq9_36.S :=
  PieceQ.S_of hRS rfl rfl s0_110_ok
theorem pq9_36_K (hRS : Inputs.PsiBoundRS62) : pq9_36.ModelOK :=
  PieceQ.modelOK_of (c := s0_110) lemma_3_4_i_qrh_holds hRS rfl s0_110_ok sig0_110_check rfl gm0_110_one_top
    gm0_110_one_primes gm0_110_lam_top gm0_110_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_37 : PieceQ :=
  { qp := s0_120.qp, S := s0_120.S, wl := 66821465755291638874, wh := 66821465755300028456, wbl := 3033418021, wbh := 3041806631,
    b := 2315751402361601654784, b' := 2547326542597762056192, rJa := 5818493273932297936, rJb := 358680059, rb := 3, r2 := 4643999908365879338,
    k := 6, cn := 18446744073709551616, lamn := 83028176693979283456,
    lg1 := gm0_120_one.lgs.getD 0 0, lgm1 := gm0_120_one.lgs.getD 1 0,
    lgl := gm0_120_lam.lgs.getD 0 0, lgml := gm0_120_lam.lgs.getD 1 0, sg := sig0_120.ts.sum,
    Sm := 7122160044697067144, lE := (1830133794327763632905 : ℤ), i := 6, lV := (62326781163448016962 : ℤ), ly := (90076073401694802411 : ℤ), ln2 := (48682015155243249394 : ℤ),
    li := (45838437015715028175 : ℤ), la := (27416558555749593918 : ℤ), llh := (27749292238297117099 : ℤ), lN := (528320743051586473449 : ℤ), lD := (712353725397628836271 : ℤ) }
theorem pq9_37_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_37.pr.N pq9_37.pr.δ θ ≤ fx P pq9_37.S :=
  PieceQ.S_of hRS rfl rfl s0_120_ok
theorem pq9_37_K (hRS : Inputs.PsiBoundRS62) : pq9_37.ModelOK :=
  PieceQ.modelOK_of (c := s0_120) lemma_3_4_i_qrh_holds hRS rfl s0_120_ok sig0_120_check rfl gm0_120_one_top
    gm0_120_one_primes gm0_120_lam_top gm0_120_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_38 : PieceQ :=
  { qp := s0_126.qp, S := s0_126.S, wl := 65933877638861401947, wh := 65933877638869791483, wbl := 980639568, wbh := 989028178,
    b := 2547326542597762056192, b' := 2802059196857538576384, rJa := 5247753257872771375, rJb := 110645404, rb := 3, r2 := 4643999908365879338,
    k := 6, cn := 18446744073709551616, lamn := 85271596904356642816,
    lg1 := gm0_126_one.lgs.getD 0 0, lgm1 := gm0_126_one.lgs.getD 1 0,
    lgl := gm0_126_lam.lgs.getD 0 0, lgml := gm0_126_lam.lgs.getD 1 0, sg := sig0_126.ts.sum,
    Sm := 9404940847673721909, lE := (1942715726944604037011 : ℤ), i := 6, lV := (64057167241016896632 : ℤ), ly := (92298275349955078296 : ℤ), ln2 := (48682015155243249394 : ℤ),
    li := (45838437015715028175 : ℤ), la := (28002028527664815788 : ℤ), llh := (28241108108988513313 : ℤ), lN := (581542072696534936736 : ℤ), lD := (738990168648253100505 : ℤ) }
theorem pq9_38_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_38.pr.N pq9_38.pr.δ θ ≤ fx P pq9_38.S :=
  PieceQ.S_of hRS rfl rfl s0_126_ok
theorem pq9_38_K (hRS : Inputs.PsiBoundRS62) : pq9_38.ModelOK :=
  PieceQ.modelOK_of (c := s0_126) lemma_3_4_i_qrh_holds hRS rfl s0_126_ok sig0_126_check rfl gm0_126_one_top
    gm0_126_one_primes gm0_126_lam_top gm0_126_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_39 : PieceQ :=
  { qp := s0_130.qp, S := s0_130.S, wl := 65365656104891990403, wh := 65365656104900379911, wbl := 460588514, wbh := 468977124,
    b := 2802059196857538576384, b' := 3082265116543292538880, rJa := 4911748098519350334, rJb := 50584341, rb := 3, r2 := 4643999908365879338,
    k := 7, cn := 18446744073709551616, lamn := 96143828915278266368,
    lg1 := gm0_130_one.lgs.getD 0 0, lgm1 := gm0_130_one.lgs.getD 1 0,
    lgl := gm0_130_lam.lgs.getD 0 0, lgml := gm0_130_lam.lgs.getD 1 0, sg := sig0_130.ts.sum,
    Sm := 6434831143846643098, lE := (2259745632729337819357 : ℤ), i := 7, lV := (65229317283843799969 : ℤ), ly := (95684106032263178361 : ℤ), ln2 := (51145234580793845423 : ℤ),
    li := (48682015155276803827 : ℤ), la := (31214070818314495223 : ℤ), llh := (30454788748469710042 : ℤ), lN := (620532036808111901074 : ℤ), lD := (874986461424661351890 : ℤ) }
theorem pq9_39_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_39.pr.N pq9_39.pr.δ θ ≤ fx P pq9_39.S :=
  PieceQ.S_of hRS rfl rfl s0_130_ok
theorem pq9_39_K (hRS : Inputs.PsiBoundRS62) : pq9_39.ModelOK :=
  PieceQ.modelOK_of (c := s0_130) lemma_3_4_i_qrh_holds hRS rfl s0_130_ok sig0_130_check rfl gm0_130_one_top
    gm0_130_one_primes gm0_130_lam_top gm0_130_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_40 : PieceQ :=
  { qp := s0_134.qp, S := s0_134.S, wl := 64814905963721002403, wh := 64814905963729391885, wbl := 215155450, wbh := 223544060,
    b := 3082265116543292538880, b' := 3390491628197622317056, rJa := 4606349241515238199, rJb := 23150907, rb := 3, r2 := 4643999908365879338,
    k := 7, cn := 18446744073709551616, lamn := 97650439867400945664,
    lg1 := gm0_134_one.lgs.getD 0 0, lgm1 := gm0_134_one.lgs.getD 1 0,
    lgl := gm0_134_lam.lgs.getD 2 0, lgml := gm0_134_lam.lgs.getD 3 0, sg := sig0_134.ts.sum,
    Sm := 6553332054874104538, lE := (2347749273317764512446 : ℤ), i := 7, lV := (66416774968999144071 : ℤ), ly := (97158389811498504272 : ℤ), ln2 := (51145234580793845423 : ℤ),
    li := (48682015155276803827 : ℤ), la := (31566208559050523401 : ℤ), llh := (30741614842549691851 : ℤ), lN := (662642501931289376844 : ℤ), lD := (895610908593119316855 : ℤ) }
theorem pq9_40_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_40.pr.N pq9_40.pr.δ θ ≤ fx P pq9_40.S :=
  PieceQ.S_of hRS rfl rfl s0_134_ok
theorem pq9_40_K (hRS : Inputs.PsiBoundRS62) : pq9_40.ModelOK :=
  PieceQ.modelOK_of (c := s0_134) lemma_3_4_i_qrh_holds hRS rfl s0_134_ok sig0_134_check rfl gm0_134_one_top
    gm0_134_one_primes gm0_134_lam_top gm0_134_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_41 : PieceQ :=
  { qp := s0_134.qp, S := s0_134.S, wl := 64814905963721002403, wh := 64814905963729391885, wbl := 215155450, wbh := 223544060,
    b := 3390491628197622317056, b' := 3729540791017384968192, rJa := 4606349241515238199, rJb := 23150907, rb := 3, r2 := 4643999908365879338,
    k := 8, cn := 36893488147419103232, lamn := 84394009069576667136,
    lg1 := gm0_134_one.lgs.getD 0 0, lgm1 := gm0_134_one.lgs.getD 1 0,
    lgl := gm0_134_lam.lgs.getD 0 0, lgml := gm0_134_lam.lgs.getD 1 0, sg := sig0_134.ts.sum,
    Sm := 4471496218785119454, lE := (2633388808357475897316 : ℤ), i := 8, lV := (66913819639208904575 : ℤ), ly := (94964096112334268709 : ℤ), ln2 := (53317948095771757721 : ℤ),
    li := (51145234580827399856 : ℤ), la := (34029427984601119430 : ℤ), llh := (28050276473175695784 : ℤ), lN := (681088161618001708427 : ℤ), lD := (953779390733153108467 : ℤ) }
theorem pq9_41_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_41.pr.N pq9_41.pr.δ θ ≤ fx P pq9_41.S :=
  PieceQ.S_of hRS rfl rfl s0_134_ok
theorem pq9_41_K (hRS : Inputs.PsiBoundRS62) : pq9_41.ModelOK :=
  PieceQ.modelOK_of (c := s0_134) lemma_3_4_i_qrh_holds hRS rfl s0_134_ok sig0_134_check rfl gm0_134_one_top
    gm0_134_one_primes gm0_134_lam_top gm0_134_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_42 : PieceQ :=
  { qp := s0_138.qp, S := s0_138.S, wl := 64280599183474465975, wh := 64280599183482855432, wbl := 99325690, wbh := 107714300,
    b := 3729540791017384968192, b' := 4102494870119124041728, rJa := 4327981623009305093, rJb := 10607380, rb := 3, r2 := 4643999908365879338,
    k := 7, cn := 18446744073709551616, lamn := 92668538009613271040,
    lg1 := gm0_138_one.lgs.getD 0 0, lgm1 := gm0_138_one.lgs.getD 1 0,
    lgl := gm0_138_lam.lgs.getD 0 0, lgml := gm0_138_lam.lgs.getD 1 0, sg := sig0_138.ts.sum,
    Sm := 7412303965755653821, lE := (2439024177143123786589 : ℤ), i := 7, lV := (67619824807544041303 : ℤ), ly := (97395473264715034167 : ℤ), ln2 := (51145234580793845423 : ℤ),
    li := (48682015155276803827 : ℤ), la := (31902946157465822634 : ℤ), llh := (29775648457221324513 : ℤ), lN := (708160812132142620884 : ℤ), lD := (898927804262375050447 : ℤ) }
theorem pq9_42_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_42.pr.N pq9_42.pr.δ θ ≤ fx P pq9_42.S :=
  PieceQ.S_of hRS rfl rfl s0_138_ok
theorem pq9_42_K (hRS : Inputs.PsiBoundRS62) : pq9_42.ModelOK :=
  PieceQ.modelOK_of (c := s0_138) lemma_3_4_i_qrh_holds hRS rfl s0_138_ok sig0_138_check rfl gm0_138_one_top
    gm0_138_one_primes gm0_138_lam_top gm0_138_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_43 : PieceQ :=
  { qp := s0_144.qp, S := s0_144.S, wl := 63507935968224740745, wh := 63507935968233130168, wbl := 29368239, wbh := 37756849,
    b := 4102494870119124041728, b' := 4512744357131036655616, rJa := 3954514610131709345, rJb := 3298056, rb := 3, r2 := 4643999908365879338,
    k := 8, cn := 18446744073709551616, lamn := 103771530665706061824,
    lg1 := gm0_144_one.lgs.getD 0 0, lgm1 := gm0_144_one.lgs.getD 1 0,
    lgl := gm0_144_lam.lgs.getD 0 0, lgml := gm0_144_lam.lgs.getD 1 0, sg := sig0_144.ts.sum,
    Sm := 6267350636422590845, lE := (2846406876066548651194 : ℤ), i := 8, lV := (69454182806889507210 : ℤ), ly := (101317313576384621229 : ℤ), ln2 := (53317948095771757721 : ℤ),
    li := (51145234580827399856 : ℤ), la := (34844261043351771703 : ℤ), llh := (31863130769545445669 : ℤ), lN := (783538067523412231423 : ℤ), lD := (1055356213689960835504 : ℤ) }
theorem pq9_43_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_43.pr.N pq9_43.pr.δ θ ≤ fx P pq9_43.S :=
  PieceQ.S_of hRS rfl rfl s0_144_ok
theorem pq9_43_K (hRS : Inputs.PsiBoundRS62) : pq9_43.ModelOK :=
  PieceQ.modelOK_of (c := s0_144) lemma_3_4_i_qrh_holds hRS rfl s0_144_ok sig0_144_check rfl gm0_144_one_top
    gm0_144_one_primes gm0_144_lam_top gm0_144_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_44 : PieceQ :=
  { qp := s0_150.qp, S := s0_150.S, wl := 62767323364061719968, wh := 62767323364070109388, wbl := 6687114, wbh := 15075724,
    b := 4512744357131036655616, b' := 4964018792844140478464, rJa := 3626404053991703474, rJb := 1030234, rb := 3, r2 := 4643999908365879338,
    k := 8, cn := 18446744073709551616, lamn := 106577638458333708288,
    lg1 := gm0_150_one.lgs.getD 0 0, lgm1 := gm0_150_one.lgs.getD 1 0,
    lgl := gm0_150_lam.lgs.getD 0 0, lgml := gm0_150_lam.lgs.getD 1 0, sg := sig0_150.ts.sum,
    Sm := 7078915175019962178, lE := (3009150149789674685136 : ℤ), i := 8, lV := (71324748087705589175 : ℤ), ly := (103680075935843719974 : ℤ), ln2 := (53317948095771757721 : ℤ),
    li := (51145234580827399856 : ℤ), la := (35292314692367052808 : ℤ), llh := (32355327848188462448 : ℤ), lN := (868524381890431629611 : ℤ), lD := (1093143414424021935647 : ℤ) }
theorem pq9_44_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_44.pr.N pq9_44.pr.δ θ ≤ fx P pq9_44.S :=
  PieceQ.S_of hRS rfl rfl s0_150_ok
theorem pq9_44_K (hRS : Inputs.PsiBoundRS62) : pq9_44.ModelOK :=
  PieceQ.modelOK_of (c := s0_150) lemma_3_4_i_qrh_holds hRS rfl s0_150_ok sig0_150_check rfl gm0_150_one_top
    gm0_150_one_primes gm0_150_lam_top gm0_150_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_45 : PieceQ :=
  { qp := s0_156.qp, S := s0_156.S, wl := 62056246368998863403, wh := 62056246369007252764, wbl := 0, wbh := 7722204,
    b := 4964018792844140478464, b' := 5460420672128555155456, rJa := 3336654433748715221, rJb := 325055, rb := 3, r2 := 4643999908365879338,
    k := 9, cn := 18446744073709551616, lamn := 118340110292398145536,
    lg1 := gm0_156_one.lgs.getD 0 0, lgm1 := gm0_156_one.lgs.getD 1 0,
    lgl := gm0_156_lam.lgs.getD 0 0, lgml := gm0_156_lam.lgs.getD 1 0, sg := sig0_156.ts.sum,
    Sm := 6171175963572545331, lE := (3467426463026872908872 : ℤ), i := 9, lV := (73231865035327454409 : ℤ), ly := (107518364997554666336 : ℤ), ln2 := (55261506563585747463 : ℤ),
    li := (53317948095805312154 : ℤ), la := (37885466893274351296 : ℤ), llh := (34286499962277543576 : ℤ), lN := (964515227888719973059 : ℤ), lD := (1264002008678826243972 : ℤ) }
theorem pq9_45_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_45.pr.N pq9_45.pr.δ θ ≤ fx P pq9_45.S :=
  PieceQ.S_of hRS rfl rfl s0_156_ok
theorem pq9_45_K (hRS : Inputs.PsiBoundRS62) : pq9_45.ModelOK :=
  PieceQ.modelOK_of (c := s0_156) lemma_3_4_i_qrh_holds hRS rfl s0_156_ok sig0_156_check rfl gm0_156_one_top
    gm0_156_one_primes gm0_156_lam_top gm0_156_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_46 : PieceQ :=
  { qp := s0_166.qp, S := s0_166.S, wl := 60930806812291694540, wh := 60930806812300083856, wbl := 0, wbh := 4734107,
    b := 5460420672128555155456, b' := 6006462739341411090432, rJa := 2923961764673297893, rJb := 51038, rb := 3, r2 := 4643999908365879338,
    k := 9, cn := 4611686018427387904, lamn := 147546441575935901696,
    lg1 := gm0_166_one.lgs.getD 0 0, lgm1 := gm0_166_one.lgs.getD 1 0,
    lgl := gm0_166_lam.lgs.getD 0 0, lgml := gm0_166_lam.lgs.getD 1 0, sg := sig0_166.ts.sum,
    Sm := 13956021513660522687, lE := (3769343999008177448927 : ℤ), i := 9, lV := (76271591262342104883 : ℤ), ly := (114627078000618178641 : ℤ), ln2 := (55261506563585747463 : ℤ),
    li := (53317948095805312154 : ℤ), la := (38530730907201921698 : ℤ), llh := (38355486738326405408 : ℤ), lN := (1139587331669568084110 : ℤ), lD := (1391932557406420390946 : ℤ) }
theorem pq9_46_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_46.pr.N pq9_46.pr.δ θ ≤ fx P pq9_46.S :=
  PieceQ.S_of hRS rfl rfl s0_166_ok
theorem pq9_46_K (hRS : Inputs.PsiBoundRS62) : pq9_46.ModelOK :=
  PieceQ.modelOK_of (c := s0_166) lemma_3_4_i_qrh_holds hRS rfl s0_166_ok sig0_166_check rfl gm0_166_one_top
    gm0_166_one_primes gm0_166_lam_top gm0_166_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_47 : PieceQ :=
  { qp := s0_172.qp, S := s0_172.S, wl := 60288233964441661816, wh := 60288233964450051108, wbl := 0, wbh := 4369316,
    b := 6006462739341411090432, b' := 6607109013275553038336, rJa := 2711291216390191759, rJb := 18787, rb := 3, r2 := 4643999908365879338,
    k := 10, cn := 4611686018427387904, lamn := 161484310705179590656,
    lg1 := gm0_172_one.lgs.getD 0 0, lgm1 := gm0_172_one.lgs.getD 1 0,
    lgl := gm0_172_lam.lgs.getD 0 0, lgml := gm0_172_lam.lgs.getD 1 0, sg := sig0_172.ts.sum,
    Sm := 12730043667866358683, lE := (4298184194265849881207 : ℤ), i := 10, lV := (78298827820536481728 : ℤ), ly := (118319410027786456627 : ℤ), ln2 := (57019669058055368867 : ℤ),
    li := (55261506563619301896 : ℤ), la := (40831324116715167425 : ℤ), llh := (40020582207300306548 : ℤ), lN := (1273450257957513554678 : ℤ), lD := (1585452738303608461496 : ℤ) }
theorem pq9_47_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_47.pr.N pq9_47.pr.δ θ ≤ fx P pq9_47.S :=
  PieceQ.S_of hRS rfl rfl s0_172_ok
theorem pq9_47_K (hRS : Inputs.PsiBoundRS62) : pq9_47.ModelOK :=
  PieceQ.modelOK_of (c := s0_172) lemma_3_4_i_qrh_holds hRS rfl s0_172_ok sig0_172_check rfl gm0_172_one_top
    gm0_172_one_primes gm0_172_lam_top gm0_172_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_48 : PieceQ :=
  { qp := s0_176.qp, S := s0_176.S, wl := 59872423937598434764, wh := 59872423937606824041, wbl := 0, wbh := 4276900,
    b := 6607109013275553038336, b' := 7267819914603108761600, rJa := 2581850718567441902, rJb := 10426, rb := 3, r2 := 4643999908365879338,
    k := 11, cn := 18446744073709551616, lamn := 145210858190904295424,
    lg1 := gm0_176_one.lgs.getD 0 0, lgm1 := gm0_176_one.lgs.getD 1 0,
    lgl := gm0_176_lam.lgs.getD 0 0, lgml := gm0_176_lam.lgs.getD 1 0, sg := sig0_176.ts.sum,
    Sm := 8809117211238489091, lE := (4814511239482827500604 : ℤ), i := 11, lV := (79852506857697227134 : ℤ), ly := (117913655432013034148 : ℤ), ln2 := (58624745660884129402 : ℤ),
    li := (57019669058088923300 : ℤ), la := (42816031093383501048 : ℤ), llh := (38061148574366138663 : ℤ), lN := (1386476697230959678812 : ℤ), lD := (1699988854668467561309 : ℤ) }
theorem pq9_48_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_48.pr.N pq9_48.pr.δ θ ≤ fx P pq9_48.S :=
  PieceQ.S_of hRS rfl rfl s0_176_ok
theorem pq9_48_K (hRS : Inputs.PsiBoundRS62) : pq9_48.ModelOK :=
  PieceQ.modelOK_of (c := s0_176) lemma_3_4_i_qrh_holds hRS rfl s0_176_ok sig0_176_check rfl gm0_176_one_top
    gm0_176_one_primes gm0_176_lam_top gm0_176_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_49 : PieceQ :=
  { qp := s0_180.qp, S := s0_180.S, wl := 59466143396691108714, wh := 59466143396699497977, wbl := 0, wbh := 4233285,
    b := 7267819914603108761600, b' := 7994601906063420686336, rJa := 2461246501311224987, rJb := 6164, rb := 3, r2 := 4643999908365879338,
    k := 12, cn := 18446744073709551616, lamn := 156082190973360406528,
    lg1 := gm0_180_one.lgs.getD 0 0, lgm1 := gm0_180_one.lgs.getD 1 0,
    lgl := gm0_180_lam.lgs.getD 0 0, lgml := gm0_180_lam.lgs.getD 1 0, sg := sig0_180.ts.sum,
    Sm := 6141636799545675432, lE := (5319630154791902293028 : ℤ), i := 12, lV := (81224639877901341051 : ℤ), ly := (120617566879284834970 : ℤ), ln2 := (60101273004304603516 : ℤ),
    li := (58624745660917683835 : ℤ), la := (44639021291902570766 : ℤ), llh := (39392927001433825569 : ℤ), lN := (1494527532765781117980 : ℤ), lD := (1884243033198283802361 : ℤ) }
theorem pq9_49_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_49.pr.N pq9_49.pr.δ θ ≤ fx P pq9_49.S :=
  PieceQ.S_of hRS rfl rfl s0_180_ok
theorem pq9_49_K (hRS : Inputs.PsiBoundRS62) : pq9_49.ModelOK :=
  PieceQ.modelOK_of (c := s0_180) lemma_3_4_i_qrh_holds hRS rfl s0_180_ok sig0_180_check rfl gm0_180_one_top
    gm0_180_one_primes gm0_180_lam_top gm0_180_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_50 : PieceQ :=
  { qp := s0_184.qp, S := s0_184.S, wl := 59068973356410726329, wh := 59068973356419115577, wbl := 0, wbh := 4212702,
    b := 7994601906063420686336, b' := 8794062096669763174400, rJa := 2348700123584022915, rJb := 3830, rb := 3, r2 := 4643999908365879338,
    k := 13, cn := 18446744073709551616, lamn := 167016779716056285184,
    lg1 := gm0_184_one.lgs.getD 0 0, lgm1 := gm0_184_one.lgs.getD 1 0,
    lgl := gm0_184_lam.lgs.getD 0 0, lgml := gm0_184_lam.lgs.getD 1 0, sg := sig0_184.ts.sum,
    Sm := 5925421769741105562, lE := (5848082170141566067068 : ℤ), i := 13, lV := (82612432895633631599 : ℤ), ly := (123254417549005269616 : ℤ), ln2 := (61468323800445905054 : ℤ),
    li := (60101273004338157949 : ℤ), la := (46325264812419168982 : ℤ), llh := (40641984653421969666 : ℤ), lN := (1612301034473234161284 : ℤ), lD := (2074554775927052441580 : ℤ) }
theorem pq9_50_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_50.pr.N pq9_50.pr.δ θ ≤ fx P pq9_50.S :=
  PieceQ.S_of hRS rfl rfl s0_184_ok
theorem pq9_50_K (hRS : Inputs.PsiBoundRS62) : pq9_50.ModelOK :=
  PieceQ.modelOK_of (c := s0_184) lemma_3_4_i_qrh_holds hRS rfl s0_184_ok sig0_184_check rfl gm0_184_one_top
    gm0_184_one_primes gm0_184_lam_top gm0_184_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_51 : PieceQ :=
  { qp := s0_190.qp, S := s0_190.S, wl := 58489449921941083795, wh := 58489449921949473023, wbl := 0, wbh := 4200270,
    b := 8794062096669763174400, b' := 9673468306336740540416, rJa := 2193488841955243872, rJb := 1984, rb := 3, r2 := 4643999908365879338,
    k := 14, cn := 18446744073709551616, lamn := 178837568896631635968,
    lg1 := gm0_190_one.lgs.getD 0 0, lgm1 := gm0_190_one.lgs.getD 1 0,
    lgl := gm0_190_lam.lgs.getD 0 0, lgml := gm0_190_lam.lgs.getD 1 0, sg := sig0_190.ts.sum,
    Sm := 5901630684048469925, lE := (6512758552065436079671 : ℤ), i := 14, lV := (84723067284809289901 : ℤ), ly := (126626508049670354531 : ℤ), ln2 := (62741017643676031442 : ℤ),
    li := (61468323800479459487 : ℤ), la := (47992408336233185526 : ℤ), llh := (41903440764911396279 : ℤ), lN := (1809294744124590621231 : ℤ), lD := (2293212720860791131670 : ℤ) }
theorem pq9_51_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_51.pr.N pq9_51.pr.δ θ ≤ fx P pq9_51.S :=
  PieceQ.S_of hRS rfl rfl s0_190_ok
theorem pq9_51_K (hRS : Inputs.PsiBoundRS62) : pq9_51.ModelOK :=
  PieceQ.modelOK_of (c := s0_190) lemma_3_4_i_qrh_holds hRS rfl s0_190_ok sig0_190_check rfl gm0_190_one_top
    gm0_190_one_primes gm0_190_lam_top gm0_190_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_52 : PieceQ :=
  { qp := s0_196.qp, S := s0_196.S, wl := 57928328492608622521, wh := 57928328492617011731, wbl := 0, wbh := 4196239,
    b := 9673468306336740540416, b' := 10640815136970415013888, rJa := 2052813567310046903, rJb := 1060, rb := 3, r2 := 4643999908365879338,
    k := 15, cn := 18446744073709551616, lamn := 190882067972317151232,
    lg1 := gm0_196_one.lgs.getD 0 0, lgm1 := gm0_196_one.lgs.getD 1 0,
    lgl := gm0_196_lam.lgs.getD 0 0, lgml := gm0_196_lam.lgs.getD 1 0, sg := sig0_196.ts.sum,
    Sm := 5955580553027036356, lE := (7224135624392428098517 : ℤ), i := 15, lV := (86867726615031814736 : ℤ), ly := (129973486214743195486 : ℤ), ln2 := (63931543225996501082 : ℤ),
    li := (62741017643709585875 : ℤ), la := (49548952801861446538 : ℤ), llh := (43105759599761712399 : ℤ), lN := (2033939804756953155400 : ℤ), lD := (2522015385463608226754 : ℤ) }
theorem pq9_52_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_52.pr.N pq9_52.pr.δ θ ≤ fx P pq9_52.S :=
  PieceQ.S_of hRS rfl rfl s0_196_ok
theorem pq9_52_K (hRS : Inputs.PsiBoundRS62) : pq9_52.ModelOK :=
  PieceQ.modelOK_of (c := s0_196) lemma_3_4_i_qrh_holds hRS rfl s0_196_ok sig0_196_check rfl gm0_196_one_top
    gm0_196_one_primes gm0_196_lam_top gm0_196_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_53 : PieceQ :=
  { qp := s0_202.qp, S := s0_202.S, wl := 57384498969526769188, wh := 57384498969535158380, wbl := 0, wbh := 4194932,
    b := 10640815136970415013888, b' := 11704896650667456724992, rJa := 1924931772304938188, rJb := 576, rb := 3, r2 := 4643999908365879338,
    k := 16, cn := 18446744073709551616, lamn := 202797253658559610880,
    lg1 := gm0_202_one.lgs.getD 0 0, lgm1 := gm0_202_one.lgs.getD 1 0,
    lgl := gm0_202_lam.lgs.getD 0 0, lgml := gm0_202_lam.lgs.getD 1 0, sg := sig0_202.ts.sum,
    Sm := 7305548432051655378, lE := (7986178833760140235710 : ℤ), i := 16, lV := (89045620763979910202 : ℤ), ly := (133268348008041613655 : ℤ), ln2 := (65049870109209703307 : ℤ),
    li := (63931543226030055515 : ℤ), la := (51008252560454782621 : ℤ), llh := (44222727244112035102 : ℤ), lN := (2290427318914004409153 : ℤ), lD := (2760118045127033505699 : ℤ) }
theorem pq9_53_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_53.pr.N pq9_53.pr.δ θ ≤ fx P pq9_53.S :=
  PieceQ.S_of hRS rfl rfl s0_202_ok
theorem pq9_53_K (hRS : Inputs.PsiBoundRS62) : pq9_53.ModelOK :=
  PieceQ.modelOK_of (c := s0_202) lemma_3_4_i_qrh_holds hRS rfl s0_202_ok sig0_202_check rfl gm0_202_one_top
    gm0_202_one_primes gm0_202_lam_top gm0_202_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_54 : PieceQ :=
  { qp := s0_210.qp, S := s0_210.S, wl := 56684553927199250520, wh := 56684553927207639691, wbl := 0, wbh := 4194445,
    b := 11704896650667456724992, b' := 12875386315734203236352, rJa := 1771778620169674952, rJb := 259, rb := 3, r2 := 4643999908365879338,
    k := 17, cn := 4611686018427387904, lamn := 254035622886948503552,
    lg1 := gm0_210_one.lgs.getD 0 0, lgm1 := gm0_210_one.lgs.getD 1 0,
    lgl := gm0_210_lam.lgs.getD 0 0, lgml := gm0_210_lam.lgs.getD 1 0, sg := sig0_210.ts.sum,
    Sm := 13717170745320515748, lE := (8910426725425441746820 : ℤ), i := 17, lV := (91905012022622509474 : ℤ), ly := (140283196265022036231 : ℤ), ln2 := (66104256740974413380 : ℤ),
    li := (65049870109243257740 : ℤ), la := (52463323067814815238 : ℤ), llh := (48378184242449858407 : ℤ), lN := (2676600694631271542315 : ℤ), lD := (3135605952522047909715 : ℤ) }
theorem pq9_54_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_54.pr.N pq9_54.pr.δ θ ≤ fx P pq9_54.S :=
  PieceQ.S_of hRS rfl rfl s0_210_ok
theorem pq9_54_K (hRS : Inputs.PsiBoundRS62) : pq9_54.ModelOK :=
  PieceQ.modelOK_of (c := s0_210) lemma_3_4_i_qrh_holds hRS rfl s0_210_ok sig0_210_check rfl gm0_210_one_top
    gm0_210_one_primes gm0_210_lam_top gm0_210_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_55 : PieceQ :=
  { qp := s0_214.qp, S := s0_214.S, wl := 56344751658662143672, wh := 56344751658670532833, wbl := 0, wbh := 4194371,
    b := 12875386315734203236352, b' := 14162924947307625447424, rJa := 1701796836899370449, rJb := 172, rb := 3, r2 := 4643999908365879338,
    k := 18, cn := 4611686018427387904, lamn := 266542258506757931008,
    lg1 := gm0_214_one.lgs.getD 0 0, lgm1 := gm0_214_one.lgs.getD 1 0,
    lgl := gm0_214_lam.lgs.getD 0 0, lgml := gm0_214_lam.lgs.getD 1 0, sg := sig0_214.ts.sum,
    Sm := 16179693419742461588, lE := (9627639107676497703461 : ℤ), i := 18, lV := (93410307179159226803 : ℤ), ly := (142675010485794786581 : ℤ), ln2 := (67101620934523815915 : ℤ),
    li := (66104256741007967813 : ℤ), la := (53677462143542358890 : ℤ), llh := (49264703306685891427 : ℤ), lN := (2905263448549685189677 : ℤ), lD := (3370588118765193909287 : ℤ) }
theorem pq9_55_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_55.pr.N pq9_55.pr.δ θ ≤ fx P pq9_55.S :=
  PieceQ.S_of hRS rfl rfl s0_214_ok
theorem pq9_55_K (hRS : Inputs.PsiBoundRS62) : pq9_55.ModelOK :=
  PieceQ.modelOK_of (c := s0_214) lemma_3_4_i_qrh_holds hRS rfl s0_214_ok sig0_214_check rfl gm0_214_one_top
    gm0_214_one_primes gm0_214_lam_top gm0_214_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_56 : PieceQ :=
  { qp := s0_216.qp, S := s0_216.S, wl := 56177282248472736333, wh := 56177282248481125489, wbl := 0, wbh := 4194351,
    b := 14162924947307625447424, b' := 15579217442038389669888, rJa := 1668309786894961777, rJb := 152, rb := 3, r2 := 4643999908365879338,
    k := 20, cn := 18446744073709551616, lamn := 246282392571098497024,
    lg1 := gm0_216_one.lgs.getD 0 0, lgm1 := gm0_216_one.lgs.getD 1 0,
    lgl := gm0_216_lam.lgs.getD 0 0, lgml := gm0_216_lam.lgs.getD 1 0, sg := sig0_216.ts.sum,
    Sm := 6211123938139548981, lE := (10641818161364417301459 : ℤ), i := 20, lV := (94251605132653900990 : ℤ), ly := (142058019815450613472 : ℤ), ln2 := (68947834880536189033 : ℤ),
    li := (68047815208821957556 : ℤ), la := (55698858286818121770 : ℤ), llh := (47806414682847044131 : ℤ), lN := (3041427932136568299549 : ℤ), lD := (3647270075723255758747 : ℤ) }
theorem pq9_56_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_56.pr.N pq9_56.pr.δ θ ≤ fx P pq9_56.S :=
  PieceQ.S_of hRS rfl rfl s0_216_ok
theorem pq9_56_K (hRS : Inputs.PsiBoundRS62) : pq9_56.ModelOK :=
  PieceQ.modelOK_of (c := s0_216) lemma_3_4_i_qrh_holds hRS rfl s0_216_ok sig0_216_check rfl gm0_216_one_top
    gm0_216_one_primes gm0_216_lam_top gm0_216_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_57 : PieceQ :=
  { qp := s0_222.qp, S := s0_222.S, wl := 55684246844459473481, wh := 55684246844467862622, wbl := 0, wbh := 4194320,
    b := 15579217442038389669888, b' := 17137139186242229895168, rJa := 1573423743093307852, rJb := 105, rb := 3, r2 := 4643999908365879338,
    k := 22, cn := 18446744073709551616, lamn := 267415858313708273664,
    lg1 := gm0_222_one.lgs.getD 0 0, lgm1 := gm0_222_one.lgs.getD 1 0,
    lgl := gm0_222_lam.lgs.getD 0 0, lgml := gm0_222_lam.lgs.getD 1 0, sg := sig0_222.ts.sum,
    Sm := 6187570837364898290, lE := (12030209618881705004278 : ℤ), i := 22, lV := (96533713425365174293 : ℤ), ly := (145858777595269956910 : ℤ), ln2 := (70625967991027497678 : ℤ),
    li := (69805977703291578960 : ℤ), la := (57682749460555819512 : ℤ), llh := (49325064169955114267 : ℤ), lN := (3443641718272754386478 : ℤ), lD := (4106095316100904067851 : ℤ) }
theorem pq9_57_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_57.pr.N pq9_57.pr.δ θ ≤ fx P pq9_57.S :=
  PieceQ.S_of hRS rfl rfl s0_222_ok
theorem pq9_57_K (hRS : Inputs.PsiBoundRS62) : pq9_57.ModelOK :=
  PieceQ.modelOK_of (c := s0_222) lemma_3_4_i_qrh_holds hRS rfl s0_222_ok sig0_222_check rfl gm0_222_one_top
    gm0_222_one_primes gm0_222_lam_top gm0_222_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_58 : PieceQ :=
  { qp := s0_226.qp, S := s0_226.S, wl := 55363088021284311349, wh := 55363088021292700480, wbl := 0, wbh := 4194312,
    b := 17137139186242229895168, b' := 18850853104866455191552, rJa := 1514478198044219131, rJb := 73, rb := 3, r2 := 4643999908365879338,
    k := 24, cn := 18446744073709551616, lamn := 288092797486095859712,
    lg1 := gm0_226_one.lgs.getD 0 0, lgm1 := gm0_226_one.lgs.getD 1 0,
    lgl := gm0_226_lam.lgs.getD 0 0, lgml := gm0_226_lam.lgs.getD 1 0, sg := sig0_226.ts.sum,
    Sm := 5722640877551019927, lE := (13282987415936126071787 : ℤ), i := 24, lV := (98071364109660257553 : ℤ), ly := (148770298856924174967 : ℤ), ln2 := (72164087191580305163 : ℤ),
    li := (71411054306120339494 : ℤ), la := (59432120003393423320 : ℤ), llh := (50698934747314249064 : ℤ), lN := (3744105257199672704431 : ℤ), lD := (4546002591671355517931 : ℤ) }
theorem pq9_58_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_58.pr.N pq9_58.pr.δ θ ≤ fx P pq9_58.S :=
  PieceQ.S_of hRS rfl rfl s0_226_ok
theorem pq9_58_K (hRS : Inputs.PsiBoundRS62) : pq9_58.ModelOK :=
  PieceQ.modelOK_of (c := s0_226) lemma_3_4_i_qrh_holds hRS rfl s0_226_ok sig0_226_check rfl gm0_226_one_top
    gm0_226_one_primes gm0_226_lam_top gm0_226_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_59 : PieceQ :=
  { qp := s0_230.qp, S := s0_230.S, wl := 55047707453412456002, wh := 55047707453420845145, wbl := 0, wbh := 4194309,
    b := 18850853104866455191552, b' := 20735938415353101549568, rJa := 1458697658822348685, rJb := 72, rb := 3, r2 := 4643999908365879338,
    k := 26, cn := 18446744073709551616, lamn := 308408701145659211776,
    lg1 := gm0_230_one.lgs.getD 0 0, lgm1 := gm0_230_one.lgs.getD 1 0,
    lgl := gm0_230_lam.lgs.getD 0 0, lgml := gm0_230_lam.lgs.getD 1 0, sg := sig0_230.ts.sum,
    Sm := 5703677420366793874, lE := (14591040776250354102370 : ℤ), i := 26, lV := (99621682874298692312 : ℤ), ly := (151577638039384134680 : ℤ), ln2 := (73583767821064697359 : ℤ),
    li := (72887581649540813609 : ℤ), la := (61048244104783297878 : ℤ), llh := (51955955165135774018 : ℤ), lN := (4073493005617512072569 : ℤ), lD := (4997692414575902163498 : ℤ) }
theorem pq9_59_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_59.pr.N pq9_59.pr.δ θ ≤ fx P pq9_59.S :=
  PieceQ.S_of hRS rfl rfl s0_230_ok
theorem pq9_59_K (hRS : Inputs.PsiBoundRS62) : pq9_59.ModelOK :=
  PieceQ.modelOK_of (c := s0_230) lemma_3_4_i_qrh_holds hRS rfl s0_230_ok sig0_230_check rfl gm0_230_one_top
    gm0_230_one_primes gm0_230_lam_top gm0_230_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_60 : PieceQ :=
  { qp := s0_236.qp, S := s0_236.S, wl := 54585037633326226441, wh := 54585037633334615551, wbl := 0, wbh := 4194307,
    b := 20735938415353101549568, b' := 22809532256888415059968, rJa := 1380484860706599518, rJb := 70, rb := 3, r2 := 4643999908365879338,
    k := 28, cn := 18446744073709551616, lamn := 328644333126561103872,
    lg1 := gm0_236_one.lgs.getD 0 0, lgm1 := gm0_236_one.lgs.getD 1 0,
    lgl := gm0_236_lam.lgs.getD 0 0, lgml := gm0_236_lam.lgs.getD 1 0, sg := sig0_236.ts.sum,
    Sm := 5857774048492943980, lE := (16234011867174661854321 : ℤ), i := 28, lV := (101970294764645778377 : ℤ), ly := (155098545248226402568 : ℤ), ln2 := (74901953041415754072 : ℤ),
    li := (74254632445682115147 : ℤ), la := (62616331042405550638 : ℤ), llh := (53128250483630955840 : ℤ), lN := (4628322748443230879906 : ℤ), lD := (5506173422704789956996 : ℤ) }
theorem pq9_60_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_60.pr.N pq9_60.pr.δ θ ≤ fx P pq9_60.S :=
  PieceQ.S_of hRS rfl rfl s0_236_ok
theorem pq9_60_K (hRS : Inputs.PsiBoundRS62) : pq9_60.ModelOK :=
  PieceQ.modelOK_of (c := s0_236) lemma_3_4_i_qrh_holds hRS rfl s0_236_ok sig0_236_check rfl gm0_236_one_top
    gm0_236_one_primes gm0_236_lam_top gm0_236_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_61 : PieceQ :=
  { qp := s0_240.qp, S := s0_240.S, wl := 54283252713959960438, wh := 54283252713968349540, wbl := 0, wbh := 4194306,
    b := 22809532256888415059968, b' := 25090485482577259921408, rJa := 1331694141858788064, rJb := 69, rb := 3, r2 := 4643999908365879338,
    k := 30, cn := 18446744073709551616, lamn := 347120053099100962816,
    lg1 := gm0_240_one.lgs.getD 0 0, lgm1 := gm0_240_one.lgs.getD 1 0,
    lgl := gm0_240_lam.lgs.getD 0 0, lgml := gm0_240_lam.lgs.getD 1 0, sg := sig0_240.ts.sum,
    Sm := 5783969934007193636, lE := (17685323655192630781185 : ℤ), i := 30, lV := (103550988127539555912 : ℤ), ly := (157688175581925879109 : ℤ), ln2 := (76132191758716680142 : ℤ),
    li := (75527326288912241535 : ℤ), la := (64017761191575075143 : ℤ), llh := (54137187454436654846 : ℤ), lN := (5043553772693890445007 : ℤ), lD := (5981717349359368514601 : ℤ) }
theorem pq9_61_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_61.pr.N pq9_61.pr.δ θ ≤ fx P pq9_61.S :=
  PieceQ.S_of hRS rfl rfl s0_240_ok
theorem pq9_61_K (hRS : Inputs.PsiBoundRS62) : pq9_61.ModelOK :=
  PieceQ.modelOK_of (c := s0_240) lemma_3_4_i_qrh_holds hRS rfl s0_240_ok sig0_240_check rfl gm0_240_one_top
    gm0_240_one_primes gm0_240_lam_top gm0_240_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_62 : PieceQ :=
  { qp := s0_244.qp, S := s0_244.S, wl := 53986591349441700199, wh := 53986591349450089293, wbl := 0, wbh := 4194306,
    b := 25090485482577259921408, b' := 27599534030834989268992, rJa := 1285375746049982009, rJb := 68, rb := 3, r2 := 4643999908365879338,
    k := 33, cn := 18446744073709551616, lamn := 376442310151816347648,
    lg1 := gm0_244_one.lgs.getD 0 0, lgm1 := gm0_244_one.lgs.getD 1 0,
    lgl := gm0_244_lam.lgs.getD 0 0, lgml := gm0_244_lam.lgs.getD 1 0, sg := sig0_244.ts.sum,
    Sm := 5659023838579090882, lE := (19645452592581927166462 : ℤ), i := 33, lV := (105143517208256656439 : ℤ), ly := (160776627035952788146 : ℤ), ln2 := (77836178754412358967 : ℤ),
    li := (77285488783381862938 : ℤ), la := (65899999226179792743 : ℤ), llh := (55633109827746463356 : ℤ), lN := (5499470326387671271059 : ℤ), lD := (6672284902286184488380 : ℤ) }
theorem pq9_62_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_62.pr.N pq9_62.pr.δ θ ≤ fx P pq9_62.S :=
  PieceQ.S_of hRS rfl rfl s0_244_ok
theorem pq9_62_K (hRS : Inputs.PsiBoundRS62) : pq9_62.ModelOK :=
  PieceQ.modelOK_of (c := s0_244) lemma_3_4_i_qrh_holds hRS rfl s0_244_ok sig0_244_check rfl gm0_244_one_top
    gm0_244_one_primes gm0_244_lam_top gm0_244_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_63 : PieceQ :=
  { qp := s0_252.qp, S := s0_252.S, wl := 53407980599495985163, wh := 53407980599504374242, wbl := 0, wbh := 4194306,
    b := 27599534030834989268992, b' := 30359487433918489034752, rJa := 1199519375696484894, rJb := 66, rb := 3, r2 := 4643999908365879338,
    k := 35, cn := 4611686018427387904, lamn := 458426646203405631488,
    lg1 := gm0_252_one.lgs.getD 0 0, lgm1 := gm0_252_one.lgs.getD 1 0,
    lgl := gm0_252_lam.lgs.getD 0 0, lgml := gm0_252_lam.lgs.getD 1 0, sg := sig0_252.ts.sum,
    Sm := 18032362827477433468, lE := (21913876988006923072670 : ℤ), i := 35, lV := (108323051441666560811 : ℤ), ly := (167590824409065993937 : ℤ), ln2 := (78890565386177069040 : ℤ),
    li := (78370904428474017187 : ℤ), la := (67223467705060501431 : ℤ), llh := (59267772967449764775 : ℤ), lN := (6536374942100258895961 : ℤ), lD := (7480508791968700221127 : ℤ) }
theorem pq9_63_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_63.pr.N pq9_63.pr.δ θ ≤ fx P pq9_63.S :=
  PieceQ.S_of hRS rfl rfl s0_252_ok
theorem pq9_63_K (hRS : Inputs.PsiBoundRS62) : pq9_63.ModelOK :=
  PieceQ.modelOK_of (c := s0_252) lemma_3_4_i_qrh_holds hRS rfl s0_252_ok sig0_252_check rfl gm0_252_one_top
    gm0_252_one_primes gm0_252_lam_top gm0_252_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_64 : PieceQ :=
  { qp := s0_256.qp, S := s0_256.S, wl := 53125721369634189869, wh := 53125721369642578941, wbl := 0, wbh := 4194306,
    b := 30359487433918489034752, b' := 33395436177310338777088, rJa := 1159694491720866751, rJb := 65, rb := 3, r2 := 4643999908365879338,
    k := 38, cn := 4611686018427387904, lamn := 488663643714003206144,
    lg1 := gm0_256_one.lgs.getD 0 0, lgm1 := gm0_256_one.lgs.getD 1 0,
    lgl := gm0_256_lam.lgs.getD 0 0, lgml := gm0_256_lam.lgs.getD 1 0, sg := sig0_256.ts.sum,
    Sm := 12344524722256566593, lE := (24106910938274793822256 : ℤ), i := 38, lV := (109951862573294760013 : ℤ), ly := (170397904996872834641 : ℤ), ln2 := (80367092729597543155 : ℤ),
    li := (79887929579760026008 : ℤ), la := (68854143061911121236 : ℤ), llh := (60446042423628406277 : ℤ), lN := (7140951685649380595313 : ℤ), lD := (8223796062315037736024 : ℤ) }
theorem pq9_64_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_64.pr.N pq9_64.pr.δ θ ≤ fx P pq9_64.S :=
  PieceQ.S_of hRS rfl rfl s0_256_ok
theorem pq9_64_K (hRS : Inputs.PsiBoundRS62) : pq9_64.ModelOK :=
  PieceQ.modelOK_of (c := s0_256) lemma_3_4_i_qrh_holds hRS rfl s0_256_ok sig0_256_check rfl gm0_256_one_top
    gm0_256_one_primes gm0_256_lam_top gm0_256_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_65 : PieceQ :=
  { qp := s0_260.qp, S := s0_260.S, wl := 52847965036730599360, wh := 52847965036738988426, wbl := 0, wbh := 4194306,
    b := 33395436177310338777088, b' := 36734979795041373913088, rJa := 1121765781832641948, rJb := 64, rb := 3, r2 := 4643999908365879338,
    k := 41, cn := 4611686018427387904, lamn := 517997248007792623616,
    lg1 := gm0_260_one.lgs.getD 0 0, lgm1 := gm0_260_one.lgs.getD 1 0,
    lgl := gm0_260_lam.lgs.getD 0 0, lgml := gm0_260_lam.lgs.getD 1 0, sg := sig0_260.ts.sum,
    Sm := 12180393315419449189, lE := (26398800972534984047436 : ℤ), i := 41, lV := (111590923337449541247 : ℤ), ly := (173112328333863054923 : ℤ), ln2 := (81734143525738844693 : ℤ),
    li := (81289622158990454562 : ℤ), la := (70366097022728978196 : ℤ), llh := (61521404996463845325 : ℤ), lN := (7805682091117575890439 : ℤ), lD := (8984480803751941696053 : ℤ) }
theorem pq9_65_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_65.pr.N pq9_65.pr.δ θ ≤ fx P pq9_65.S :=
  PieceQ.S_of hRS rfl rfl s0_260_ok
theorem pq9_65_K (hRS : Inputs.PsiBoundRS62) : pq9_65.ModelOK :=
  PieceQ.modelOK_of (c := s0_260) lemma_3_4_i_qrh_holds hRS rfl s0_260_ok sig0_260_check rfl gm0_260_one_top
    gm0_260_one_primes gm0_260_lam_top gm0_260_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_66 : PieceQ :=
  { qp := s0_264.qp, S := s0_264.S, wl := 52574574061369974461, wh := 52574574061378363519, wbl := 0, wbh := 4194306,
    b := 36734979795041373913088, b' := 40408477774545514659840, rJa := 1085616130184868033, rJb := 63, rb := 3, r2 := 4643999908365879338,
    k := 45, cn := 4611686018427387904, lamn := 558785261489752965120,
    lg1 := gm0_264_one.lgs.getD 0 0, lgm1 := gm0_264_one.lgs.getD 1 0,
    lgl := gm0_264_lam.lgs.getD 0 0, lgml := gm0_264_lam.lgs.getD 1 0, sg := sig0_264.ts.sum,
    Sm := 12107133246618729494, lE := (29271772387091261546215 : ℤ), i := 45, lV := (113239979543463389931 : ℤ), ly := (176159561451021486085 : ℤ), ln2 := (83412276636230153338 : ℤ),
    li := (83006837369002525513 : ℤ), la := (72190322720074048985 : ℤ), llh := (62919581907608427803 : ℤ), lN := (8536811095644798642260 : ℤ), lD := (9985480960793267249194 : ℤ) }
theorem pq9_66_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_66.pr.N pq9_66.pr.δ θ ≤ fx P pq9_66.S :=
  PieceQ.S_of hRS rfl rfl s0_264_ok
theorem pq9_66_K (hRS : Inputs.PsiBoundRS62) : pq9_66.ModelOK :=
  PieceQ.modelOK_of (c := s0_264) lemma_3_4_i_qrh_holds hRS rfl s0_264_ok sig0_264_check rfl gm0_264_one_top
    gm0_264_one_primes gm0_264_lam_top gm0_264_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_67 : PieceQ :=
  { qp := s0_268.qp, S := s0_268.S, wl := 52305417109401781326, wh := 52305417109410170378, wbl := 0, wbh := 4194306,
    b := 40408477774545514659840, b' := 48490173329454617591808, rJa := 1051137269795088922, rJb := 62, rb := 3, r2 := 4643999908365879338,
    k := 50, cn := 18446744073709551616, lamn := 541096174370969354240,
    lg1 := gm0_268_one.lgs.getD 0 0, lgm1 := gm0_268_one.lgs.getD 1 0,
    lgl := gm0_268_lam.lgs.getD 0 0, lgml := gm0_268_lam.lgs.getD 1 0, sg := sig0_268.ts.sum,
    Sm := 5595113682751513457, lE := (32854734274171439502427 : ℤ), i := 50, lV := (114926044819182188462 : ℤ), ly := (177252227856363205515 : ℤ), ln2 := (85315689834502642946 : ℤ),
    li := (84950395836816515256 : ℤ), la := (74237771749319084706 : ℤ), llh := (62326183037231348702 : ℤ), lN := (9355085819696445940299 : ℤ), lD := (11015416438256420999784 : ℤ) }
theorem pq9_67_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_67.pr.N pq9_67.pr.δ θ ≤ fx P pq9_67.S :=
  PieceQ.S_of hRS rfl rfl s0_268_ok
theorem pq9_67_K (hRS : Inputs.PsiBoundRS62) : pq9_67.ModelOK :=
  PieceQ.modelOK_of (c := s0_268) lemma_3_4_i_qrh_holds hRS rfl s0_268_ok sig0_268_check rfl gm0_268_one_top
    gm0_268_one_primes gm0_268_lam_top gm0_268_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_68 : PieceQ :=
  { qp := s0_276.qp, S := s0_276.S, wl := 51779308785686077391, wh := 51779308785694466430, wbl := 0, wbh := 4194306,
    b := 48490173329454617591808, b' := 58188207995345539432448, rJa := 986798455559307433, rJb := 60, rb := 3, r2 := 4643999908365879338,
    k := 58, cn := 18446744073709551616, lamn := 616607713678105116672,
    lg1 := gm0_276_one.lgs.getD 0 0, lgm1 := gm0_276_one.lgs.getD 1 0,
    lgl := gm0_276_lam.lgs.getD 0 0, lgml := gm0_276_lam.lgs.getD 1 0, sg := sig0_276.ts.sum,
    Sm := 5576654388997860093, lE := (39280003431681632134275 : ℤ), i := 58, lV := (118267418758995542024 : ℤ), ly := (183003410486495149930 : ℤ), ln2 := (88003598323882501972 : ℤ),
    li := (87688261686651964165 : ℤ), la := (77174548714890020886 : ℤ), llh := (64735991727549939555 : ℤ), lN := (11215343511350503093783 : ℤ), lD := (13135571361080305814290 : ℤ) }
theorem pq9_68_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_68.pr.N pq9_68.pr.δ θ ≤ fx P pq9_68.S :=
  PieceQ.S_of hRS rfl rfl s0_276_ok
theorem pq9_68_K (hRS : Inputs.PsiBoundRS62) : pq9_68.ModelOK :=
  PieceQ.modelOK_of (c := s0_276) lemma_3_4_i_qrh_holds hRS rfl s0_276_ok sig0_276_check rfl gm0_276_one_top
    gm0_276_one_primes gm0_276_lam_top gm0_276_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_69 : PieceQ :=
  { qp := s0_284.qp, S := s0_284.S, wl := 51268700175863992742, wh := 51268700175872381770, wbl := 0, wbh := 4194306,
    b := 58188207995345539432448, b' := 69825849594414645641216, rJa := 928032197803446084, rJb := 58, rb := 3, r2 := 4643999908365879338,
    k := 68, cn := 18446744073709551616, lamn := 703530606035745505280,
    lg1 := gm0_284_one.lgs.getD 0 0, lgm1 := gm0_284_one.lgs.getD 1 0,
    lgl := gm0_284_lam.lgs.getD 0 0, lgml := gm0_284_lam.lgs.getD 1 0, sg := sig0_284.ts.sum,
    Sm := 5559402012772645159, lE := (47330705832780172859369 : ℤ), i := 68, lV := (121645572674384285426 : ℤ), ly := (188814290676424617988 : ℤ), ln2 := (90891787716320437317 : ℤ),
    li := (90622487399648569060 : ℤ), la := (80296621853257636780 : ℤ), llh := (67168718002090664212 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_69_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_69.pr.N pq9_69.pr.δ θ ≤ fx P pq9_69.S :=
  PieceQ.S_of hRS rfl rfl s0_284_ok
theorem pq9_69_K (hRS : Inputs.PsiBoundRS62) : pq9_69.ModelOK :=
  PieceQ.modelOK_of (c := s0_284) lemma_3_4_i_qrh_holds hRS rfl s0_284_ok sig0_284_check rfl gm0_284_one_top
    gm0_284_one_primes gm0_284_lam_top gm0_284_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_70 : PieceQ :=
  { qp := s0_292.qp, S := s0_292.S, wl := 50772729735412853510, wh := 50772729735421242527, wbl := 0, wbh := 4194306,
    b := 69825849594414645641216, b' := 83791019513297571414016, rJa := 874220137617239919, rJb := 57, rb := 3, r2 := 4643999908365879338,
    k := 80, cn := 18446744073709551616, lamn := 839048381985021362176,
    lg1 := gm0_292_one.lgs.getD 0 0, lgm1 := gm0_292_one.lgs.getD 1 0,
    lgl := gm0_292_lam.lgs.getD 0 0, lgml := gm0_292_lam.lgs.getD 1 0, sg := sig0_292.ts.sum,
    Sm := 5543274951945346317, lE := (57171655803823378750904 : ℤ), i := 80, lV := (125058670026058378909 : ℤ), ly := (195476910940653636779 : ℤ), ln2 := (93849587546357636998 : ℤ),
    li := (93620432499227268875 : ℤ), la := (83472181536440425749 : ℤ), llh := (70418240914645589519 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_70_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_70.pr.N pq9_70.pr.δ θ ≤ fx P pq9_70.S :=
  PieceQ.S_of hRS rfl rfl s0_292_ok
theorem pq9_70_K (hRS : Inputs.PsiBoundRS62) : pq9_70.ModelOK :=
  PieceQ.modelOK_of (c := s0_292) lemma_3_4_i_qrh_holds hRS rfl s0_292_ok sig0_292_check rfl gm0_292_one_top
    gm0_292_one_primes gm0_292_lam_top gm0_292_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_71 : PieceQ :=
  { qp := s0_300.qp, S := s0_300.S, wl := 50290605792525934899, wh := 50290605792534323905, wbl := 0, wbh := 4194306,
    b := 83791019513297571414016, b' := 100549223415957082341376, rJa := 824826866236046435, rJb := 55, rb := 3, r2 := 4643999908365879338,
    k := 95, cn := 36893488147419103232, lamn := 769633934319019884544,
    lg1 := gm0_300_one.lgs.getD 0 0, lgm1 := gm0_300_one.lgs.getD 1 0,
    lgl := gm0_300_lam.lgs.getD 0 0, lgml := gm0_300_lam.lgs.getD 1 0, sg := sig0_300.ts.sum,
    Sm := 3561372657619225726, lE := (69724011949604922524269 : ℤ), i := 95, lV := (128522191366177608176 : ℤ), ly := (197347493594275950535 : ℤ), ln2 := (96983671596492096381 : ℤ),
    li := (96790510207754583708 : ℤ), la := (86810401929905682706 : ℤ), llh := (68825302228148674008 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_71_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_71.pr.N pq9_71.pr.δ θ ≤ fx P pq9_71.S :=
  PieceQ.S_of hRS rfl rfl s0_300_ok
theorem pq9_71_K (hRS : Inputs.PsiBoundRS62) : pq9_71.ModelOK :=
  PieceQ.modelOK_of (c := s0_300) lemma_3_4_i_qrh_holds hRS rfl s0_300_ok sig0_300_check rfl gm0_300_one_top
    gm0_300_one_primes gm0_300_lam_top gm0_300_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_72 : PieceQ :=
  { qp := s0_308.qp, S := s0_308.S, wl := 49821599190845897957, wh := 49821599190854286953, wbl := 0, wbh := 4194306,
    b := 100549223415957082341376, b' := 120659068099148495454208, rJa := 779386969136195238, rJb := 54, rb := 3, r2 := 4643999908365879338,
    k := 112, cn := 36893488147419103232, lamn := 888532840570462404608,
    lg1 := gm0_308_one.lgs.getD 0 0, lgm1 := gm0_308_one.lgs.getD 1 0,
    lgl := gm0_308_lam.lgs.getD 0 0, lgml := gm0_308_lam.lgs.getD 1 0, sg := sig0_308.ts.sum,
    Sm := 3470017327950982938, lE := (84319667259894324593928 : ℤ), i := 112, lV := (131996712330571995979 : ℤ), ly := (203472011405025852580 : ℤ), ln2 := (99991221874144470985 : ℤ),
    li := (99827249736087426466 : ℤ), la := (90006496836365200584 : ℤ), llh := (71475299074504188251 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_72_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_72.pr.N pq9_72.pr.δ θ ≤ fx P pq9_72.S :=
  PieceQ.S_of hRS rfl rfl s0_308_ok
theorem pq9_72_K (hRS : Inputs.PsiBoundRS62) : pq9_72.ModelOK :=
  PieceQ.modelOK_of (c := s0_308) lemma_3_4_i_qrh_holds hRS rfl s0_308_ok sig0_308_check rfl gm0_308_one_top
    gm0_308_one_primes gm0_308_lam_top gm0_308_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_73 : PieceQ :=
  { qp := s0_316.qp, S := s0_316.S, wl := 49365036875769596463, wh := 49365036875777985450, wbl := 0, wbh := 4194306,
    b := 120659068099148495454208, b' := 144790881718978184478720, rJa := 737494365386096415, rJb := 52, rb := 3, r2 := 4643999908365879338,
    k := 129, cn := 18446744073709551616, lamn := 927182767119627059200,
    lg1 := gm0_316_one.lgs.getD 0 0, lgm1 := gm0_316_one.lgs.getD 1 0,
    lgl := gm0_316_lam.lgs.getD 0 0, lgml := gm0_316_lam.lgs.getD 1 0, sg := sig0_316.ts.sum,
    Sm := 5500518470464320477, lE := (100002305488340741798116 : ℤ), i := 129, lV := (135489619838820352759 : ℤ), ly := (207750364622065910336 : ℤ), ln2 := (102576470922704472536 : ℤ),
    li := (102434024314718275055 : ℤ), la := (92764463288419983881 : ℤ), llh := (72260744783295889227 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_73_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_73.pr.N pq9_73.pr.δ θ ≤ fx P pq9_73.S :=
  PieceQ.S_of hRS rfl rfl s0_316_ok
theorem pq9_73_K (hRS : Inputs.PsiBoundRS62) : pq9_73.ModelOK :=
  PieceQ.modelOK_of (c := s0_316) lemma_3_4_i_qrh_holds hRS rfl s0_316_ok sig0_316_check rfl gm0_316_one_top
    gm0_316_one_primes gm0_316_lam_top gm0_316_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_74 : PieceQ :=
  { qp := s0_324.qp, S := s0_324.S, wl := 48920296282732599538, wh := 48920296282740988516, wbl := 0, wbh := 4194306,
    b := 144790881718978184478720, b' := 173749058062773821374464, rJa := 698793489803229055, rJb := 51, rb := 3, r2 := 4643999908365879338,
    k := 154, cn := 36893488147419103232, lamn := 1179403224085513502720,
    lg1 := gm0_324_one.lgs.getD 0 0, lgm1 := gm0_324_one.lgs.getD 1 0,
    lgl := gm0_324_lam.lgs.getD 0 0, lgml := gm0_324_lam.lgs.getD 1 0, sg := sig0_324.ts.sum,
    Sm := 3444530345528334044, lE := (122322877714339964021587 : ℤ), i := 154, lV := (139034958106573146515 : ℤ), ly := (215734231928377248844 : ℤ), ln2 := (105821081031913893502 : ℤ),
    li := (105701684213348949911 : ℤ), la := (96175724931012164664 : ℤ), llh := (76699273821854433979 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_74_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_74.pr.N pq9_74.pr.δ θ ≤ fx P pq9_74.S :=
  PieceQ.S_of hRS rfl rfl s0_324_ok
theorem pq9_74_K (hRS : Inputs.PsiBoundRS62) : pq9_74.ModelOK :=
  PieceQ.modelOK_of (c := s0_324) lemma_3_4_i_qrh_holds hRS rfl s0_324_ok sig0_324_check rfl gm0_324_one_top
    gm0_324_one_primes gm0_324_lam_top gm0_324_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_75 : PieceQ :=
  { qp := s0_332.qp, S := s0_332.S, wl := 48486800410066479230, wh := 48486800410074868200, wbl := 0, wbh := 4194306,
    b := 173749058062773821374464, b' := 208498869675328572227584, rJa := 662971963264190555, rJb := 50, rb := 3, r2 := 4643999908365879338,
    k := 178, cn := 18446744073709551616, lamn := 1315456946684033236992,
    lg1 := gm0_332_one.lgs.getD 0 0, lgm1 := gm0_332_one.lgs.getD 1 0,
    lgl := gm0_332_lam.lgs.getD 0 0, lgml := gm0_332_lam.lgs.getD 1 0, sg := sig0_332.ts.sum,
    Sm := 5476002738863430008, lE := (145512854219974309290968 : ℤ), i := 178, lV := (142587528145428745296 : ℤ), ly := (221300734935947399312 : ℤ), ln2 := (108476687017123872432 : ℤ),
    li := (108373343642815594886 : ℤ), la := (98983911745793899998 : ℤ), llh := (78713206790568985665 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_75_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_75.pr.N pq9_75.pr.δ θ ≤ fx P pq9_75.S :=
  PieceQ.S_of hRS rfl rfl s0_332_ok
theorem pq9_75_K (hRS : Inputs.PsiBoundRS62) : pq9_75.ModelOK :=
  PieceQ.modelOK_of (c := s0_332) lemma_3_4_i_qrh_holds hRS rfl s0_332_ok sig0_332_check rfl gm0_332_one_top
    gm0_332_one_primes gm0_332_lam_top gm0_332_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_76 : PieceQ :=
  { qp := s0_340.qp, S := s0_340.S, wl := 48064013478597835326, wh := 48064013478606224287, wbl := 0, wbh := 4194306,
    b := 208498869675328572227584, b' := 250198643610394273251328, rJa := 629754471398236041, rJb := 49, rb := 3, r2 := 4643999908365879338,
    k := 212, cn := 18446744073709551616, lamn := 1317947552904592752640,
    lg1 := gm0_340_one.lgs.getD 0 0, lgm1 := gm0_340_one.lgs.getD 1 0,
    lgl := gm0_340_lam.lgs.getD 0 0, lgml := gm0_340_lam.lgs.getD 1 0, sg := sig0_340.ts.sum,
    Sm := 5464730582638555990, lE := (177304499311140443253265 : ℤ), i := 212, lV := (146175346397668304366 : ℤ), ly := (224923446110443990022 : ℤ), ln2 := (111684693130411663502 : ℤ),
    li := (111597884762839303060 : ℤ), la := (102338386770043318211 : ℤ), llh := (78748099712826017305 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_76_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_76.pr.N pq9_76.pr.δ θ ≤ fx P pq9_76.S :=
  PieceQ.S_of hRS rfl rfl s0_340_ok
theorem pq9_76_K (hRS : Inputs.PsiBoundRS62) : pq9_76.ModelOK :=
  PieceQ.modelOK_of (c := s0_340) lemma_3_4_i_qrh_holds hRS rfl s0_340_ok sig0_340_check rfl gm0_340_one_top
    gm0_340_one_primes gm0_340_lam_top gm0_340_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_77 : PieceQ :=
  { qp := s0_348.qp, S := s0_348.S, wl := 47651437096090279772, wh := 47651437096098668739, wbl := 0, wbh := 4194306,
    b := 250198643610394273251328, b' := 300238372332473101058048, rJa := 598897629629984825, rJb := 48, rb := 3, r2 := 4643999908365879338,
    k := 243, cn := 4611686018427387904, lamn := 2087513038041426165760,
    lg1 := gm0_348_one.lgs.getD 0 0, lgm1 := gm0_348_one.lgs.getD 1 0,
    lgl := gm0_348_lam.lgs.getD 0 0, lgml := gm0_348_lam.lgs.getD 1 0, sg := sig0_348.ts.sum,
    Sm := 11950341065249781966, lE := (209841335571133754591252 : ℤ), i := 243, lV := (149783311523373552362 : ℤ), ly := (237015027904970838936 : ℤ), ln2 := (114191164027297703279 : ℤ),
    li := (114115407271684131069 : ℤ), la := (104979682230623576650 : ℤ), llh := (87231716381647618224 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_77_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_77.pr.N pq9_77.pr.δ θ ≤ fx P pq9_77.S :=
  PieceQ.S_of hRS rfl rfl s0_348_ok
theorem pq9_77_K (hRS : Inputs.PsiBoundRS62) : pq9_77.ModelOK :=
  PieceQ.modelOK_of (c := s0_348) lemma_3_4_i_qrh_holds hRS rfl s0_348_ok sig0_348_check rfl gm0_348_one_top
    gm0_348_one_primes gm0_348_lam_top gm0_348_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_78 : PieceQ :=
  { qp := s0_356.qp, S := s0_356.S, wl := 47248606857664845602, wh := 47248606857673234548, wbl := 0, wbh := 4194306,
    b := 300238372332473101058048, b' := 360286046798967694426112, rJa := 570185657343663329, rJb := 47, rb := 3, r2 := 4643999908365879338,
    k := 293, cn := 18446744073709551616, lamn := 2471759951319180247040,
    lg1 := gm0_356_one.lgs.getD 0 0, lgm1 := gm0_356_one.lgs.getD 1 0,
    lgl := gm0_356_lam.lgs.getD 0 0, lgml := gm0_356_lam.lgs.getD 1 0, sg := sig0_356.ts.sum,
    Sm := 5443988704561277269, lE := (258251042490036872512343 : ℤ), i := 293, lV := (153422684460078224054 : ℤ), ly := (243771107459771881929 : ℤ), ln2 := (117629850035796215644 : ℤ),
    li := (117566999058252341212 : ℤ), la := (108549283700087267780 : ℤ), llh := (90348422999743989524 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_78_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_78.pr.N pq9_78.pr.δ θ ≤ fx P pq9_78.S :=
  PieceQ.S_of hRS rfl rfl s0_356_ok
theorem pq9_78_K (hRS : Inputs.PsiBoundRS62) : pq9_78.ModelOK :=
  PieceQ.modelOK_of (c := s0_356) lemma_3_4_i_qrh_holds hRS rfl s0_356_ok sig0_356_check rfl gm0_356_one_top
    gm0_356_one_primes gm0_356_lam_top gm0_356_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_79 : PieceQ :=
  { qp := s0_360.qp, S := s0_360.S, wl := 47050709958811754658, wh := 47050709958820143600, wbl := 0, wbh := 4194306,
    b := 360286046798967694426112, b' := 432343256158761193046016, rJa := 556573201568769201, rJb := 46, rb := 3, r2 := 4643999908365879338,
    k := 353, cn := 36893488147419103232, lamn := 900027648306116820992,
    lg1 := gm0_360_one.lgs.getD 0 0, lgm1 := gm0_360_one.lgs.getD 1 0,
    lgl := gm0_360_lam.lgs.getD 0 0, lgml := gm0_360_lam.lgs.getD 1 0, sg := sig0_360.ts.sum,
    Sm := 3396392608397806786, lE := (307015179463827010637865 : ℤ), i := 353, lV := (155252665318623943344 : ℤ), ly := (226965076525751637722 : ℤ), ln2 := (121055726694378097271 : ℤ),
    li := (121003543508060113467 : ℤ), la := (112042789879467548230 : ℤ), llh := (71712411207178026028 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_79_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_79.pr.N pq9_79.pr.δ θ ≤ fx P pq9_79.S :=
  PieceQ.S_of hRS rfl rfl s0_360_ok
theorem pq9_79_K (hRS : Inputs.PsiBoundRS62) : pq9_79.ModelOK :=
  PieceQ.modelOK_of (c := s0_360) lemma_3_4_i_qrh_holds hRS rfl s0_360_ok sig0_360_check rfl gm0_360_one_top
    gm0_360_one_primes gm0_360_lam_top gm0_360_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_80 : PieceQ :=
  { qp := s0_368.qp, S := s0_368.S, wl := 46661695170107579987, wh := 46661695170115968922, wbl := 0, wbh := 4194306,
    b := 432343256158761193046016, b' := 518811907390513445076992, rJa := 530725461927487061, rJb := 45, rb := 3, r2 := 4643999908365879338,
    k := 402, cn := 36893488147419103232, lamn := 1487013446844841197568,
    lg1 := gm0_368_one.lgs.getD 0 0, lgm1 := gm0_368_one.lgs.getD 1 0,
    lgl := gm0_368_lam.lgs.getD 0 0, lgml := gm0_368_lam.lgs.getD 1 0, sg := sig0_368.ts.sum,
    Sm := 3387192640076277318, lE := (361719441516648803409628 : ℤ), i := 402, lV := (158919725944104928758 : ℤ), ly := (239894238240939378422 : ℤ), ln2 := (123447156117835405215 : ℤ),
    li := (123401325674235622649 : ℤ), la := (114550621802373627156 : ℤ), llh := (80974512296884781314 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_80_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_80.pr.N pq9_80.pr.δ θ ≤ fx P pq9_80.S :=
  PieceQ.S_of hRS rfl rfl s0_368_ok
theorem pq9_80_K (hRS : Inputs.PsiBoundRS62) : pq9_80.ModelOK :=
  PieceQ.modelOK_of (c := s0_368) lemma_3_4_i_qrh_holds hRS rfl s0_368_ok sig0_368_check rfl gm0_368_one_top
    gm0_368_one_primes gm0_368_lam_top gm0_368_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_81 : PieceQ :=
  { qp := s0_376.qp, S := s0_376.S, wl := 46281395175790473181, wh := 46281395175798862109, wbl := 0, wbh := 4194306,
    b := 518811907390513445076992, b' := 622574288868616160935936, rJa := 506581231186256990, rJb := 44, rb := 3, r2 := 4643999908365879338,
    k := 480, cn := 36893488147419103232, lamn := 1840728709348972036096,
    lg1 := gm0_376_one.lgs.getD 0 0, lgm1 := gm0_376_one.lgs.getD 1 0,
    lgl := gm0_376_lam.lgs.getD 0 0, lgml := gm0_376_lam.lgs.getD 1 0, sg := sig0_376.ts.sum,
    Sm := 3378455023101500635, lE := (441415390695751330128504 : ℤ), i := 480, lV := (162607433734202960629 : ℤ), ly := (247518330331885414975 : ℤ), ln2 := (126710951610026115183 : ℤ),
    li := (126672560869722864174 : ℤ), la := (117927009278973468790 : ℤ), llh := (84910896597732785996 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_81_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_81.pr.N pq9_81.pr.δ θ ≤ fx P pq9_81.S :=
  PieceQ.S_of hRS rfl rfl s0_376_ok
theorem pq9_81_K (hRS : Inputs.PsiBoundRS62) : pq9_81.ModelOK :=
  PieceQ.modelOK_of (c := s0_376) lemma_3_4_i_qrh_holds hRS rfl s0_376_ok sig0_376_check rfl gm0_376_one_top
    gm0_376_one_primes gm0_376_lam_top gm0_376_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_82 : PieceQ :=
  { qp := s0_384.qp, S := s0_384.S, wl := 45909442784739249553, wh := 45909442784747638475, wbl := 0, wbh := 4194306,
    b := 622574288868616160935936, b' := 747089146642339339436032, rJa := 483995927094548741, rJb := 43, rb := 3, r2 := 4643999908365879338,
    k := 576, cn := 36893488147419103232, lamn := 1987473859423719653376,
    lg1 := gm0_384_one.lgs.getD 0 0, lgm1 := gm0_384_one.lgs.getD 1 0,
    lgl := gm0_384_lam.lgs.getD 0 0, lgml := gm0_384_lam.lgs.getD 1 0, sg := sig0_384.ts.sum,
    Sm := 3370163051154147214, lE := (540632976646407556262150 : ℤ), i := 576, lV := (166314925669638978562 : ℤ), ly := (252640740739297539954 : ℤ), ln2 := (130067797796474267690 : ℤ),
    li := (130035799967021246112 : ℤ), la := (121390800344094344579 : ℤ), llh := (86325815069708893041 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_82_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_82.pr.N pq9_82.pr.δ θ ≤ fx P pq9_82.S :=
  PieceQ.S_of hRS rfl rfl s0_384_ok
theorem pq9_82_K (hRS : Inputs.PsiBoundRS62) : pq9_82.ModelOK :=
  PieceQ.modelOK_of (c := s0_384) lemma_3_4_i_qrh_holds hRS rfl s0_384_ok sig0_384_check rfl gm0_384_one_top
    gm0_384_one_primes gm0_384_lam_top gm0_384_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_83 : PieceQ :=
  { qp := s0_392.qp, S := s0_392.S, wl := 45545493522015470900, wh := 45545493522023859816, wbl := 0, wbh := 4194306,
    b := 747089146642339339436032, b' := 896506975970807234166784, rJa := 462839885172416099, rJb := 42, rb := 3, r2 := 4643999908365879338,
    k := 656, cn := 18446744073709551616, lamn := 3198425424619903647744,
    lg1 := gm0_392_one.lgs.getD 0 0, lgm1 := gm0_392_one.lgs.getD 1 0,
    lgl := gm0_392_lam.lgs.getD 0 0, lgml := gm0_392_lam.lgs.getD 1 0, sg := sig0_392.ts.sum,
    Sm := 5404430254226415283, lE := (636740205286557006976376 : ℤ), i := 656, lV := (170039313865800992817 : ℤ), ly := (265141983123849856564 : ℤ), ln2 := (132462955365267036524 : ℤ),
    li := (132434856739801077201 : ℤ), la := (123886089020908478329 : ℤ), llh := (95102669258099195397 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_83_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_83.pr.N pq9_83.pr.δ θ ≤ fx P pq9_83.S :=
  PieceQ.S_of hRS rfl rfl s0_392_ok
theorem pq9_83_K (hRS : Inputs.PsiBoundRS62) : pq9_83.ModelOK :=
  PieceQ.modelOK_of (c := s0_392) lemma_3_4_i_qrh_holds hRS rfl s0_392_ok sig0_392_check rfl gm0_392_one_top
    gm0_392_one_primes gm0_392_lam_top gm0_392_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_84 : PieceQ :=
  { qp := s0_400.qp, S := s0_400.S, wl := 45189223792886831721, wh := 45189223792895220631, wbl := 0, wbh := 4194306,
    b := 896506975970807234166784, b' := 1075808371164968600469504, rJa := 442996556537468620, rJb := 41, rb := 3, r2 := 4643999908365879338,
    k := 785, cn := 18446744073709551616, lamn := 3699952240646404177920,
    lg1 := gm0_400_one.lgs.getD 0 0, lgm1 := gm0_400_one.lgs.getD 1 0,
    lgl := gm0_400_lam.lgs.getD 0 0, lgml := gm0_400_lam.lgs.getD 1 0, sg := sig0_400.ts.sum,
    Sm := 5396759480909496056, lE := (778291034533586825335933 : ℤ), i := 785, lV := (173783880111799764258 : ℤ), ly := (271573525681634347487 : ℤ), ln2 := (135769954345606985515 : ℤ),
    li := (135746470263444326977 : ℤ), la := (127289867040055228469 : ℤ), llh := (97789645569884914878 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_84_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_84.pr.N pq9_84.pr.δ θ ≤ fx P pq9_84.S :=
  PieceQ.S_of hRS rfl rfl s0_400_ok
theorem pq9_84_K (hRS : Inputs.PsiBoundRS62) : pq9_84.ModelOK :=
  PieceQ.modelOK_of (c := s0_400) lemma_3_4_i_qrh_holds hRS rfl s0_400_ok sig0_400_check rfl gm0_400_one_top
    gm0_400_one_primes gm0_400_lam_top gm0_400_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_85 : PieceQ :=
  { qp := s0_404.qp, S := s0_404.S, wl := 45013872929041604269, wh := 45013872929049993176, wbl := 0, wbh := 4194306,
    b := 1075808371164968600469504, b' := 1290970045397962374250496, rJa := 433533937619958028, rJb := 41, rb := 3, r2 := 4643999908365879338,
    k := 940, cn := 36893488147419103232, lamn := 2116661544610370682880,
    lg1 := gm0_404_one.lgs.getD 0 0, lgm1 := gm0_404_one.lgs.getD 1 0,
    lgl := gm0_404_lam.lgs.getD 0 0, lgml := gm0_404_lam.lgs.getD 1 0, sg := sig0_404.ts.sum,
    Sm := 3351043395754528371, lE := (920196191117459771354250 : ℤ), i := 940, lV := (175664001493556726982 : ℤ), ly := (263151512988365064666 : ℤ), ln2 := (139090116428358751469 : ℤ),
    li := (139070502663574023909 : ℤ), la := (130658530942871870664 : ℤ), llh := (87487511494858669334 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_85_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_85.pr.N pq9_85.pr.δ θ ≤ fx P pq9_85.S :=
  PieceQ.S_of hRS rfl rfl s0_404_ok
theorem pq9_85_K (hRS : Inputs.PsiBoundRS62) : pq9_85.ModelOK :=
  PieceQ.modelOK_of (c := s0_404) lemma_3_4_i_qrh_holds hRS rfl s0_404_ok sig0_404_check rfl gm0_404_one_top
    gm0_404_one_primes gm0_404_lam_top gm0_404_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_86 : PieceQ :=
  { qp := s0_412.qp, S := s0_412.S, wl := 44668557404768734946, wh := 44668557404777123848, wbl := 0, wbh := 4194306,
    b := 1290970045397962374250496, b' := 1549164054477554795413504, rJa := 415466068510296896, rJb := 40, rb := 3, r2 := 4643999908365879338,
    k := 1126, cn := 36893488147419103232, lamn := 2284791222601617768448,
    lg1 := gm0_412_one.lgs.getD 0 0, lgm1 := gm0_412_one.lgs.getD 1 0,
    lgl := gm0_412_lam.lgs.getD 0 0, lgml := gm0_412_lam.lgs.getD 1 0, sg := sig0_412.ts.sum,
    Sm := 3344025986316963315, lE := (1125346706295405249611961 : ℤ), i := 1126, lV := (179433912882318166509 : ℤ), ly := (268331392906660563343 : ℤ), ln2 := (142417381011142239580 : ℤ),
    li := (142401005737953354901 : ℤ), la := (134075533154032465500 : ℤ), llh := (88897480024392728483 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_86_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_86.pr.N pq9_86.pr.δ θ ≤ fx P pq9_86.S :=
  PieceQ.S_of hRS rfl rfl s0_412_ok
theorem pq9_86_K (hRS : Inputs.PsiBoundRS62) : pq9_86.ModelOK :=
  PieceQ.modelOK_of (c := s0_412) lemma_3_4_i_qrh_holds hRS rfl s0_412_ok sig0_412_check rfl gm0_412_one_top
    gm0_412_one_primes gm0_412_lam_top gm0_412_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_87 : PieceQ :=
  { qp := s0_420.qp, S := s0_420.S, wl := 44330193313472637553, wh := 44330193313481026449, wbl := 0, wbh := 4194306,
    b := 1549164054477554795413504, b' := 1858996865373065808183296, rJa := 398467232874350973, rJb := 40, rb := 3, r2 := 4643999908365879338,
    k := 1283, cn := 36893488147419103232, lamn := 3914083349053307879424,
    lg1 := gm0_420_one.lgs.getD 0 0, lgm1 := gm0_420_one.lgs.getD 1 0,
    lgl := gm0_420_lam.lgs.getD 0 0, lgml := gm0_420_lam.lgs.getD 1 0, sg := sig0_420.ts.sum,
    Sm := 3337294095104693267, lE := (1326418157358227806072406 : ℤ), i := 1283, lV := (183219893637621139059 : ℤ), ly := (282047376128458293722 : ℤ), ln2 := (144823223270453408499 : ℤ),
    li := (144808851049990781028 : ℤ), la := (136566371158427419777 : ℤ), llh := (98827482490887486313 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_87_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_87.pr.N pq9_87.pr.δ θ ≤ fx P pq9_87.S :=
  PieceQ.S_of hRS rfl rfl s0_420_ok
theorem pq9_87_K (hRS : Inputs.PsiBoundRS62) : pq9_87.ModelOK :=
  PieceQ.modelOK_of (c := s0_420) lemma_3_4_i_qrh_holds hRS rfl s0_420_ok sig0_420_check rfl gm0_420_one_top
    gm0_420_one_primes gm0_420_lam_top gm0_420_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_88 : PieceQ :=
  { qp := s0_428.qp, S := s0_428.S, wl := 43998518124183648191, wh := 43998518124192037093, wbl := 0, wbh := 4194306,
    b := 1858996865373065808183296, b' := 2602595611522291755646976, rJa := 382455851153281319, rJb := 39, rb := 3, r2 := 4643999908365879338,
    k := 1538, cn := 36893488147419103232, lamn := 4767177934683136589824,
    lg1 := gm0_428_one.lgs.getD 0 0, lgm1 := gm0_428_one.lgs.getD 1 0,
    lgl := gm0_428_lam.lgs.getD 0 0, lgml := gm0_428_lam.lgs.getD 1 0, sg := sig0_428.ts.sum,
    Sm := 3330858113720133884, lE := (1623006966170010581014413 : ℤ), i := 1538, lV := (187021408874608340484 : ℤ), ly := (289486097469968133223 : ℤ), ln2 := (148164899835695574470 : ℤ),
    li := (148152909751411185299 : ℤ), la := (139990109518833125179 : ℤ), llh := (102464688595410124389 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_88_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_88.pr.N pq9_88.pr.δ θ ≤ fx P pq9_88.S :=
  PieceQ.S_of hRS rfl rfl s0_428_ok
theorem pq9_88_K (hRS : Inputs.PsiBoundRS62) : pq9_88.ModelOK :=
  PieceQ.modelOK_of (c := s0_428) lemma_3_4_i_qrh_holds hRS rfl s0_428_ok sig0_428_check rfl gm0_428_one_top
    gm0_428_one_primes gm0_428_lam_top gm0_428_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_89 : PieceQ :=
  { qp := s0_440.qp, S := s0_440.S, wl := 43513008379065344936, wh := 43513008379073733820, wbl := 0, wbh := 4194306,
    b := 2602595611522291755646976, b' := 3643633856131208350531584, rJa := 360130251394913987, rJb := 38, rb := 3, r2 := 4643999908365879338,
    k := 2151, cn := 36893488147419103232, lamn := 3599137184086483795968,
    lg1 := gm0_440_one.lgs.getD 0 0, lgm1 := gm0_440_one.lgs.getD 1 0,
    lgl := gm0_440_lam.lgs.getD 0 0, lgml := gm0_440_lam.lgs.getD 1 0, sg := sig0_440.ts.sum,
    Sm := 3321742478203582090, lE := (2301440332618520879399111 : ℤ), i := 2151, lV := (192751587107364336460 : ℤ), ly := (290031627242248287154 : ℤ), ln2 := (154349443566579460556 : ℤ),
    li := (154340869667284267815 : ℤ), la := (146291769904878175019 : ℤ), llh := (97280040134934282343 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_89_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_89.pr.N pq9_89.pr.δ θ ≤ fx P pq9_89.S :=
  PieceQ.S_of hRS rfl rfl s0_440_ok
theorem pq9_89_K (hRS : Inputs.PsiBoundRS62) : pq9_89.ModelOK :=
  PieceQ.modelOK_of (c := s0_440) lemma_3_4_i_qrh_holds hRS rfl s0_440_ok sig0_440_check rfl gm0_440_one_top
    gm0_440_one_primes gm0_440_lam_top gm0_440_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_90 : PieceQ :=
  { qp := s0_452.qp, S := s0_452.S, wl := 43041213189003287302, wh := 43041213189011676179, wbl := 0, wbh := 4194306,
    b := 3643633856131208350531584, b' := 3824888778516597657567232, rJa := 339639500488466624, rJb := 37, rb := 3, r2 := 4643999908365879338,
    k := 2858, cn := 36893488147419103232, lamn := 4572085640450377515008,
    lg1 := gm0_452_one.lgs.getD 0 0, lgm1 := gm0_452_one.lgs.getD 1 0,
    lgl := gm0_452_lam.lgs.getD 0 0, lgml := gm0_452_lam.lgs.getD 1 0, sg := sig0_452.ts.sum,
    Sm := 3313165193244459266, lE := (3142498382853041501275940 : ℤ), i := 2858, lV := (198513286829442285108 : ℤ), ly := (300207177769779052019 : ℤ), ln2 := (159589688942391687778 : ℤ),
    li := (159583235647248806563 : ℤ), la := (151641353395630764257 : ℤ), llh := (101693890940387098561 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_90_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_90.pr.N pq9_90.pr.δ θ ≤ fx P pq9_90.S :=
  PieceQ.S_of hRS rfl rfl s0_452_ok
theorem pq9_90_K (hRS : Inputs.PsiBoundRS62) : pq9_90.ModelOK :=
  PieceQ.modelOK_of (c := s0_452) lemma_3_4_i_qrh_holds hRS rfl s0_452_ok sig0_452_check rfl gm0_452_one_top
    gm0_452_one_primes gm0_452_lam_top gm0_452_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_91 : PieceQ :=
  { qp := s0_456.qp, S := s0_456.S, wl := 42886869823178110965, wh := 42886869823186499839, wbl := 0, wbh := 4194306,
    b := 3824888778516597657567232, b' := 4536804173799759632400384, rJa := 333182882879957508, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 3003, cn := 36893488147419103232, lamn := 6518916147261562945536,
    lg1 := gm0_456_one.lgs.getD 0 0, lgm1 := gm0_456_one.lgs.getD 1 0,
    lgl := gm0_456_lam.lgs.getD 0 0, lgml := gm0_456_lam.lgs.getD 1 0, sg := sig0_456.ts.sum,
    Sm := 3310423866894842877, lE := (3372311825973047673230033 : ℤ), i := 3003, lV := (200440586042145584256 : ℤ), ly := (308678250067901542845 : ℤ), ln2 := (160502301401898173431 : ℤ),
    li := (160496159652557958962 : ℤ), la := (152588664243531967689 : ℤ), llh := (108237664025806290239 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_91_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_91.pr.N pq9_91.pr.δ θ ≤ fx P pq9_91.S :=
  PieceQ.S_of hRS rfl rfl s0_456_ok
theorem pq9_91_K (hRS : Inputs.PsiBoundRS62) : pq9_91.ModelOK :=
  PieceQ.modelOK_of (c := s0_456) lemma_3_4_i_qrh_holds hRS rfl s0_456_ok sig0_456_check rfl gm0_456_one_top
    gm0_456_one_primes gm0_456_lam_top gm0_456_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_92 : PieceQ :=
  { qp := s0_460.qp, S := s0_460.S, wl := 42733944676962138355, wh := 42733944676970527238, wbl := 0, wbh := 4194306,
    b := 4536804173799759632400384, b' := 4892761871441341425123328, rJa := 326901975103088607, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 3460, cn := 36893488147419103232, lamn := 5086467467127887495168,
    lg1 := gm0_460_one.lgs.getD 0 0, lgm1 := gm0_460_one.lgs.getD 1 0,
    lgl := gm0_460_lam.lgs.getD 0 0, lgml := gm0_460_lam.lgs.getD 1 0, sg := sig0_460.ts.sum,
    Sm := 3307740575170147942, lE := (3872373648654552359313973 : ℤ), i := 3460, lV := (202371148103474081367 : ℤ), ly := (306031722025042423794 : ℤ), ln2 := (163114597048321298905 : ℤ),
    li := (163109266389721107135 : ℤ), la := (155235511278243809671 : ℤ), llh := (103660573921618674077 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_92_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_92.pr.N pq9_92.pr.δ θ ≤ fx P pq9_92.S :=
  PieceQ.S_of hRS rfl rfl s0_460_ok
theorem pq9_92_K (hRS : Inputs.PsiBoundRS62) : pq9_92.ModelOK :=
  PieceQ.modelOK_of (c := s0_460) lemma_3_4_i_qrh_holds hRS rfl s0_460_ok sig0_460_check rfl gm0_460_one_top
    gm0_460_one_primes gm0_460_lam_top gm0_460_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_93 : PieceQ :=
  { qp := s0_464.qp, S := s0_464.S, wl := 42582413170306353574, wh := 42582413170314742445, wbl := 0, wbh := 4194306,
    b := 4892761871441341425123328, b' := 5070740720262131247742976, rJa := 320790551894135727, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 3633, cn := 36893488147419103232, lamn := 7682626282221901709312,
    lg1 := gm0_464_one.lgs.getD 0 0, lgm1 := gm0_464_one.lgs.getD 1 0,
    lgl := gm0_464_lam.lgs.getD 2 0, lgml := gm0_464_lam.lgs.getD 3 0, sg := sig0_464.ts.sum,
    Sm := 3305109969014118149, lE := (4153440109403799643409440 : ℤ), i := 3633, lV := (204304913614253221772 : ℤ), ly := (315572516698705404978 : ℤ), ln2 := (164014362914109109298 : ℤ),
    li := (164009286061468893045 : ℤ), la := (156168641575029801198 : ℤ), llh := (111267603084502514855 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_93_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_93.pr.N pq9_93.pr.δ θ ≤ fx P pq9_93.S :=
  PieceQ.S_of hRS rfl rfl s0_464_ok
theorem pq9_93_K (hRS : Inputs.PsiBoundRS62) : pq9_93.ModelOK :=
  PieceQ.modelOK_of (c := s0_464) lemma_3_4_i_qrh_holds hRS rfl s0_464_ok sig0_464_check rfl gm0_464_one_top
    gm0_464_one_primes gm0_464_lam_top gm0_464_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_94 : PieceQ :=
  { qp := s0_464.qp, S := s0_464.S, wl := 42582413170306353574, wh := 42582413170314742445, wbl := 0, wbh := 4194306,
    b := 5070740720262131247742976, b' := 5101087398583691261247488, rJa := 320790551894135727, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 3633, cn := 36893488147419103232, lamn := 7682626282221901709312,
    lg1 := gm0_464_one.lgs.getD 0 0, lgm1 := gm0_464_one.lgs.getD 1 0,
    lgl := gm0_464_lam.lgs.getD 2 0, lgml := gm0_464_lam.lgs.getD 3 0, sg := sig0_464.ts.sum,
    Sm := 3305109969014118149, lE := (4153440109403799643409440 : ℤ), i := 3633, lV := (204304913614253221772 : ℤ), ly := (315572516698705404978 : ℤ), ln2 := (164014362914109109298 : ℤ),
    li := (164009286061468893045 : ℤ), la := (156168641575029801198 : ℤ), llh := (111267603084502514855 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_94_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_94.pr.N pq9_94.pr.δ θ ≤ fx P pq9_94.S :=
  PieceQ.S_of hRS rfl rfl s0_464_ok
theorem pq9_94_K (hRS : Inputs.PsiBoundRS62) : pq9_94.ModelOK :=
  PieceQ.modelOK_of (c := s0_464) lemma_3_4_i_qrh_holds hRS rfl s0_464_ok sig0_464_check rfl gm0_464_one_top
    gm0_464_one_primes gm0_464_lam_top gm0_464_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_95 : PieceQ :=
  { qp := s0_464.qp, S := s0_464.S, wl := 42582413170306353574, wh := 42582413170314742445, wbl := 0, wbh := 4194306,
    b := 5101087398583691261247488, b' := 5159730144672526695923712, rJa := 320790551894135727, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 4000, cn := 36893488147419103232, lamn := 3960944781444578279424,
    lg1 := gm0_464_one.lgs.getD 0 0, lgm1 := gm0_464_one.lgs.getD 1 0,
    lgl := gm0_464_lam.lgs.getD 0 0, lgml := gm0_464_lam.lgs.getD 1 0, sg := sig0_464.ts.sum,
    Sm := 3305109969014118149, lE := (4459663830849390119186737 : ℤ), i := 4000, lV := (204304913614253221772 : ℤ), ly := (303351938445624846977 : ℤ), ln2 := (165789130800444530688 : ℤ),
    li := (165784519690824351255 : ℤ), la := (157943875204385259407 : ℤ), llh := (99047024831421956854 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_95_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_95.pr.N pq9_95.pr.δ θ ≤ fx P pq9_95.S :=
  PieceQ.S_of hRS rfl rfl s0_464_ok
theorem pq9_95_K (hRS : Inputs.PsiBoundRS62) : pq9_95.ModelOK :=
  PieceQ.modelOK_of (c := s0_464) lemma_3_4_i_qrh_holds hRS rfl s0_464_ok sig0_464_check rfl gm0_464_one_top
    gm0_464_one_primes gm0_464_lam_top gm0_464_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_96 : PieceQ :=
  { qp := s0_468.qp, S := s0_468.S, wl := 42432251356140529073, wh := 42432251356148917941, wbl := 0, wbh := 4194306,
    b := 5159730144672526695923712, b' := 5204224856877724956884992, rJa := 314842659141978372, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 4000, cn := 36893488147419103232, lamn := 8043078994504592654336,
    lg1 := gm0_468_one.lgs.getD 0 0, lgm1 := gm0_468_one.lgs.getD 1 0,
    lgl := gm0_468_lam.lgs.getD 0 0, lgml := gm0_468_lam.lgs.getD 1 0, sg := sig0_468.ts.sum,
    Sm := 3302556103699542497, lE := (4612796526051261793202838 : ℤ), i := 4000, lV := (206241962745792032553 : ℤ), ly := (318355358580441870551 : ℤ), ln2 := (165789130800444530688 : ℤ),
    li := (165784519690824351255 : ℤ), la := (157976370500693654716 : ℤ), llh := (112113395834700169648 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_96_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_96.pr.N pq9_96.pr.δ θ ≤ fx P pq9_96.S :=
  PieceQ.S_of hRS rfl rfl s0_468_ok
theorem pq9_96_K (hRS : Inputs.PsiBoundRS62) : pq9_96.ModelOK :=
  PieceQ.modelOK_of (c := s0_468) lemma_3_4_i_qrh_holds hRS rfl s0_468_ok sig0_468_check rfl gm0_468_one_top
    gm0_468_one_primes gm0_468_lam_top gm0_468_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_97 : PieceQ :=
  { qp := s0_468.qp, S := s0_468.S, wl := 42432251356140529073, wh := 42432251356148917941, wbl := 0, wbh := 4194306,
    b := 5204224856877724956884992, b' := 5226472212980323013623808, rJa := 314842659141978372, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 4000, cn := 36893488147419103232, lamn := 8043078994504592654336,
    lg1 := gm0_468_one.lgs.getD 0 0, lgm1 := gm0_468_one.lgs.getD 1 0,
    lgl := gm0_468_lam.lgs.getD 0 0, lgml := gm0_468_lam.lgs.getD 1 0, sg := sig0_468.ts.sum,
    Sm := 3302556103699542497, lE := (4612796526051261793202838 : ℤ), i := 4000, lV := (206241962745792032553 : ℤ), ly := (318355358580441870551 : ℤ), ln2 := (165789130800444530688 : ℤ),
    li := (165784519690824351255 : ℤ), la := (157976370500693654716 : ℤ), llh := (112113395834700169648 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_97_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_97.pr.N pq9_97.pr.δ θ ≤ fx P pq9_97.S :=
  PieceQ.S_of hRS rfl rfl s0_468_ok
theorem pq9_97_K (hRS : Inputs.PsiBoundRS62) : pq9_97.ModelOK :=
  PieceQ.modelOK_of (c := s0_468) lemma_3_4_i_qrh_holds hRS rfl s0_468_ok sig0_468_check rfl gm0_468_one_top
    gm0_468_one_primes gm0_468_lam_top gm0_468_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_98 : PieceQ :=
  { qp := s0_468.qp, S := s0_468.S, wl := 42432251356140529073, wh := 42432251356148917941, wbl := 0, wbh := 4194306,
    b := 5226472212980323013623808, b' := 5237595891031622578864128, rJa := 314842659141978372, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 4000, cn := 36893488147419103232, lamn := 8043078994504592654336,
    lg1 := gm0_468_one.lgs.getD 0 0, lgm1 := gm0_468_one.lgs.getD 1 0,
    lgl := gm0_468_lam.lgs.getD 0 0, lgml := gm0_468_lam.lgs.getD 1 0, sg := sig0_468.ts.sum,
    Sm := 3302556103699542497, lE := (4612796526051261793202838 : ℤ), i := 4000, lV := (206241962745792032553 : ℤ), ly := (318355358580441870551 : ℤ), ln2 := (165789130800444530688 : ℤ),
    li := (165784519690824351255 : ℤ), la := (157976370500693654716 : ℤ), llh := (112113395834700169648 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_98_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_98.pr.N pq9_98.pr.δ θ ≤ fx P pq9_98.S :=
  PieceQ.S_of hRS rfl rfl s0_468_ok
theorem pq9_98_K (hRS : Inputs.PsiBoundRS62) : pq9_98.ModelOK :=
  PieceQ.modelOK_of (c := s0_468) lemma_3_4_i_qrh_holds hRS rfl s0_468_ok sig0_468_check rfl gm0_468_one_top
    gm0_468_one_primes gm0_468_lam_top gm0_468_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_99 : PieceQ :=
  { qp := s0_468.qp, S := s0_468.S, wl := 42432251356140529073, wh := 42432251356148917941, wbl := 0, wbh := 4194306,
    b := 5237595891031622578864128, b' := 5248719569082922144104448, rJa := 314842659141978372, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 4000, cn := 36893488147419103232, lamn := 8043078994504592654336,
    lg1 := gm0_468_one.lgs.getD 0 0, lgm1 := gm0_468_one.lgs.getD 1 0,
    lgl := gm0_468_lam.lgs.getD 0 0, lgml := gm0_468_lam.lgs.getD 1 0, sg := sig0_468.ts.sum,
    Sm := 3302556103699542497, lE := (4612796526051261793202838 : ℤ), i := 4000, lV := (206241962745792032553 : ℤ), ly := (318355358580441870551 : ℤ), ln2 := (165789130800444530688 : ℤ),
    li := (165784519690824351255 : ℤ), la := (157976370500693654716 : ℤ), llh := (112113395834700169648 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_99_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_99.pr.N pq9_99.pr.δ θ ≤ fx P pq9_99.S :=
  PieceQ.S_of hRS rfl rfl s0_468_ok
theorem pq9_99_K (hRS : Inputs.PsiBoundRS62) : pq9_99.ModelOK :=
  PieceQ.modelOK_of (c := s0_468) lemma_3_4_i_qrh_holds hRS rfl s0_468_ok sig0_468_check rfl gm0_468_one_top
    gm0_468_one_primes gm0_468_lam_top gm0_468_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_100 : PieceQ :=
  { qp := s0_468.qp, S := s0_468.S, wl := 42432251356140529073, wh := 42432251356148917941, wbl := 0, wbh := 4194306,
    b := 5248719569082922144104448, b' := 6823335439807799216832512, rJa := 314842659141978372, rJb := 36, rb := 3, r2 := 4643999908365879338,
    k := 4000, cn := 36893488147419103232, lamn := 8043078994504592654336,
    lg1 := gm0_468_one.lgs.getD 0 0, lgm1 := gm0_468_one.lgs.getD 1 0,
    lgl := gm0_468_lam.lgs.getD 0 0, lgml := gm0_468_lam.lgs.getD 1 0, sg := sig0_468.ts.sum,
    Sm := 3302556103699542497, lE := (4612796526051261793202838 : ℤ), i := 4000, lV := (206241962745792032553 : ℤ), ly := (318355358580441870551 : ℤ), ln2 := (165789130800444530688 : ℤ),
    li := (165784519690824351255 : ℤ), la := (157976370500693654716 : ℤ), llh := (112113395834700169648 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_100_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_100.pr.N pq9_100.pr.δ θ ≤ fx P pq9_100.S :=
  PieceQ.S_of hRS rfl rfl s0_468_ok
theorem pq9_100_K (hRS : Inputs.PsiBoundRS62) : pq9_100.ModelOK :=
  PieceQ.modelOK_of (c := s0_468) lemma_3_4_i_qrh_holds hRS rfl s0_468_ok sig0_468_check rfl gm0_468_one_top
    gm0_468_one_primes gm0_468_lam_top gm0_468_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_101 : PieceQ :=
  { qp := s0_476.qp, S := s0_476.S, wl := 42135944053507826125, wh := 42135944053516214989, wbl := 0, wbh := 4194306,
    b := 6823335439807799216832512, b' := 7141522358017166906753024, rJa := 303414921255631403, rJb := 35, rb := 3, r2 := 4643999908365879338,
    k := 4842, cn := 36893488147419103232, lamn := 9233725149440521535488,
    lg1 := gm0_476_one.lgs.getD 0 0, lgm1 := gm0_476_one.lgs.getD 1 0,
    lgl := gm0_476_lam.lgs.getD 0 0, lgml := gm0_476_lam.lgs.getD 1 0, sg := sig0_476.ts.sum,
    Sm := 3297547894030279191, lE := (5683427290833116551934598 : ℤ), i := 4842, lV := (210124970811719858882 : ℤ), ly := (324784950534312540388 : ℤ), ln2 := (169312275069896685933 : ℤ),
    li := (169308465726793582946 : ℤ), la := (161563534179980392833 : ℤ), llh := (114659979722643013155 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_101_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_101.pr.N pq9_101.pr.δ θ ≤ fx P pq9_101.S :=
  PieceQ.S_of hRS rfl rfl s0_476_ok
theorem pq9_101_K (hRS : Inputs.PsiBoundRS62) : pq9_101.ModelOK :=
  PieceQ.modelOK_of (c := s0_476) lemma_3_4_i_qrh_holds hRS rfl s0_476_ok sig0_476_check rfl gm0_476_one_top
    gm0_476_one_primes gm0_476_lam_top gm0_476_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_102 : PieceQ :=
  { qp := s0_480.qp, S := s0_480.S, wl := 41989753646355268499, wh := 41989753646363657362, wbl := 0, wbh := 4194306,
    b := 7141522358017166906753024, b' := 8870336071750139626127360, rJa := 297924401910310622, rJb := 35, rb := 3, r2 := 4643999908365879338,
    k := 5320, cn := 36893488147419103232, lamn := 10092091756160407830528,
    lg1 := gm0_480_one.lgs.getD 0 0, lgm1 := gm0_480_one.lgs.getD 1 0,
    lgl := gm0_480_lam.lgs.getD 0 0, lgml := gm0_480_lam.lgs.getD 1 0, sg := sig0_480.ts.sum,
    Sm := 3295119694255911357, lE := (6302248352730011250916137 : ℤ), i := 5320, lV := (212070976851301456707 : ℤ), ly := (328370679614133343935 : ℤ), ln2 := (171048609760637192085 : ℤ),
    li := (171045142653419921639 : ℤ), la := (163330961192852185782 : ℤ), llh := (116299702762882218878 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_102_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_102.pr.N pq9_102.pr.δ θ ≤ fx P pq9_102.S :=
  PieceQ.S_of hRS rfl rfl s0_480_ok
theorem pq9_102_K (hRS : Inputs.PsiBoundRS62) : pq9_102.ModelOK :=
  PieceQ.modelOK_of (c := s0_480) lemma_3_4_i_qrh_holds hRS rfl s0_480_ok sig0_480_check rfl gm0_480_one_top
    gm0_480_one_primes gm0_480_lam_top gm0_480_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_103 : PieceQ :=
  { qp := s0_488.qp, S := s0_488.S, wl := 41701191193318737892, wh := 41701191193327126750, wbl := 0, wbh := 4194306,
    b := 8870336071750139626127360, b' := 9998131301224032166215680, rJa := 287365044948476367, rJb := 34, rb := 3, r2 := 4643999908365879338,
    k := 6439, cn := 18446744073709551616, lamn := 11175457337980410134528,
    lg1 := gm0_488_one.lgs.getD 0 0, lgm1 := gm0_488_one.lgs.getD 1 0,
    lgl := gm0_488_lam.lgs.getD 0 0, lgml := gm0_488_lam.lgs.getD 1 0, sg := sig0_488.ts.sum,
    Sm := 5331451442228979792, lE := (7762251657552186601466955 : ℤ), i := 6439, lV := (215971582351132682029 : ℤ), ly := (334152261644752839629 : ℤ), ln2 := (174569489709890048968 : ℤ),
    li := (174566625086255495545 : ℤ), la := (166912297831943407124 : ℤ), llh := (118180679293670489249 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_103_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_103.pr.N pq9_103.pr.δ θ ≤ fx P pq9_103.S :=
  PieceQ.S_of hRS rfl rfl s0_488_ok
theorem pq9_103_K (hRS : Inputs.PsiBoundRS62) : pq9_103.ModelOK :=
  PieceQ.modelOK_of (c := s0_488) lemma_3_4_i_qrh_holds hRS rfl s0_488_ok sig0_488_check rfl gm0_488_one_top
    gm0_488_one_primes gm0_488_lam_top gm0_488_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_104 : PieceQ :=
  { qp := s0_492.qp, S := s0_492.S, wl := 41558777488098779522, wh := 41558777488107168379, wbl := 0, wbh := 4194306,
    b := 9998131301224032166215680, b' := 11531436893275182587707392, rJa := 282286821423483309, rJb := 34, rb := 3, r2 := 4643999908365879338,
    k := 7447, cn := 36893488147419103232, lamn := 8408263505114257424384,
    lg1 := gm0_492_one.lgs.getD 0 0, lgm1 := gm0_492_one.lgs.getD 1 0,
    lgl := gm0_492_lam.lgs.getD 0 0, lgml := gm0_492_lam.lgs.getD 1 0, sg := sig0_492.ts.sum,
    Sm := 3288109213430955096, lE := (8938061276757113749204392 : ℤ), i := 7447, lV := (217926386078585882499 : ℤ), ly := (330858872754839652660 : ℤ), ln2 := (177251959890246524797 : ℤ),
    li := (177249482986070421665 : ℤ), la := (169624287069074694050 : ℤ), llh := (112932486676304101811 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_104_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_104.pr.N pq9_104.pr.δ θ ≤ fx P pq9_104.S :=
  PieceQ.S_of hRS rfl rfl s0_492_ok
theorem pq9_104_K (hRS : Inputs.PsiBoundRS62) : pq9_104.ModelOK :=
  PieceQ.modelOK_of (c := s0_492) lemma_3_4_i_qrh_holds hRS rfl s0_492_ok sig0_492_check rfl gm0_492_one_top
    gm0_492_one_primes gm0_492_lam_top gm0_492_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_105 : PieceQ :=
  { qp := s0_496.qp, S := s0_496.S, wl := 41417581868209802120, wh := 41417581868218190984, wbl := 0, wbh := 4194306,
    b := 11531436893275182587707392, b' := 13997383821713645032701952, rJa := 277336965285647523, rJb := 34, rb := 3, r2 := 4643999908365879338,
    k := 8193, cn := 36893488147419103232, lamn := 9257534048709537431552,
    lg1 := gm0_496_one.lgs.getD 0 0, lgm1 := gm0_496_one.lgs.getD 1 0,
    lgl := gm0_496_lam.lgs.getD 0 0, lgml := gm0_496_lam.lgs.getD 1 0, sg := sig0_496.ts.sum,
    Sm := 3285861303487351606, lE := (9920260143958311545316408 : ℤ), i := 8193, lV := (219883822845923328269 : ℤ), ly := (334591305760104399547 : ℤ), ln2 := (179012824082781420733 : ℤ),
    li := (179010572695239872016 : ℤ), la := (171413995033061319100 : ℤ), llh := (114707482914231402927 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_105_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_105.pr.N pq9_105.pr.δ θ ≤ fx P pq9_105.S :=
  PieceQ.S_of hRS rfl rfl s0_496_ok
theorem pq9_105_K (hRS : Inputs.PsiBoundRS62) : pq9_105.ModelOK :=
  PieceQ.modelOK_of (c := s0_496) lemma_3_4_i_qrh_holds hRS rfl s0_496_ok sig0_496_check rfl gm0_496_one_top
    gm0_496_one_primes gm0_496_lam_top gm0_496_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_106 : PieceQ :=
  { qp := s0_504.qp, S := s0_504.S, wl := 41138767000461862543, wh := 41138767000470251394, wbl := 0, wbh := 4194306,
    b := 13997383821713645032701952, b' := 14990867961257738008264704, rJa := 267805626196042831, rJb := 33, rb := 3, r2 := 4643999908365879338,
    k := 10402, cn := 36893488147419103232, lamn := 7452769130658496774144,
    lg1 := gm0_504_one.lgs.getD 0 0, lgm1 := gm0_504_one.lgs.getD 1 0,
    lgl := gm0_504_lam.lgs.getD 0 0, lgml := gm0_504_lam.lgs.getD 1 0, sg := sig0_504.ts.sum,
    Sm := 3281516011478272688, lE := (12659445963866811126353647 : ℤ), i := 10402, lV := (223807034266804754672 : ℤ), ly := (334514302856734282802 : ℤ), ln2 := (183415915185557643982 : ℤ),
    li := (183414141886471956381 : ℤ), la := (175873309274254814644 : ℤ), llh := (110707268589979859780 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_106_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_106.pr.N pq9_106.pr.δ θ ≤ fx P pq9_106.S :=
  PieceQ.S_of hRS rfl rfl s0_504_ok
theorem pq9_106_K (hRS : Inputs.PsiBoundRS62) : pq9_106.ModelOK :=
  PieceQ.modelOK_of (c := s0_504) lemma_3_4_i_qrh_holds hRS rfl s0_504_ok sig0_504_check rfl gm0_504_one_top
    gm0_504_one_primes gm0_504_lam_top gm0_504_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_107 : PieceQ :=
  { qp := s0_508.qp, S := s0_508.S, wl := 41001109966441585614, wh := 41001109966449974463, wbl := 0, wbh := 4194306,
    b := 14990867961257738008264704, b' := 19488128349635059625492480, rJa := 263216198117835402, rJb := 33, rb := 3, r2 := 4643999908365879338,
    k := 10897, cn := 36893488147419103232, lamn := 11830103628554073800704,
    lg1 := gm0_508_one.lgs.getD 0 0, lgm1 := gm0_508_one.lgs.getD 1 0,
    lgl := gm0_508_lam.lgs.getD 0 0, lgml := gm0_508_lam.lgs.getD 1 0, sg := sig0_508.ts.sum,
    Sm := 3279390938979910579, lE := (13550779771036624421126200 : ℤ), i := 10897, lV := (225772534520191438078 : ℤ), ly := (345003338494348479509 : ℤ), ln2 := (184273413191959580572 : ℤ),
    li := (184271720441904889624 : ℤ), la := (176758040862130392567 : ℤ), llh := (119230803974207373080 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_107_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_107.pr.N pq9_107.pr.δ θ ≤ fx P pq9_107.S :=
  PieceQ.S_of hRS rfl rfl s0_508_ok
theorem pq9_107_K (hRS : Inputs.PsiBoundRS62) : pq9_107.ModelOK :=
  PieceQ.modelOK_of (c := s0_508) lemma_3_4_i_qrh_holds hRS rfl s0_508_ok sig0_508_check rfl gm0_508_one_top
    gm0_508_one_primes gm0_508_lam_top gm0_508_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_108 : PieceQ :=
  { qp := s0_516.qp, S := s0_516.S, wl := 40729205548732451773, wh := 40729205548740840618, wbl := 0, wbh := 4194306,
    b := 19488128349635059625492480, b' := 19596337350399101757292544, rJa := 254371137202224616, rJb := 32, rb := 3, r2 := 4643999908365879338,
    k := 13184, cn := 36893488147419103232, lamn := 14040738328652598476800,
    lg1 := gm0_516_one.lgs.getD 0 0, lgm1 := gm0_516_one.lgs.getD 1 0,
    lgl := gm0_516_lam.lgs.getD 2 0, lgml := gm0_516_lam.lgs.getD 3 0, sg := sig0_516.ts.sum,
    Sm := 3275254417977680852, lE := (16686588393377804292465636 : ℤ), i := 13184, lV := (229711316778174423714 : ℤ), ly := (352102334803019898721 : ℤ), ln2 := (187787527782001879416 : ℤ),
    li := (187786128658512922356 : ℤ), la := (180325370698212167344 : ℤ), llh := (122391018024895806656 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_108_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_108.pr.N pq9_108.pr.δ θ ≤ fx P pq9_108.S :=
  PieceQ.S_of hRS rfl rfl s0_516_ok
theorem pq9_108_K (hRS : Inputs.PsiBoundRS62) : pq9_108.ModelOK :=
  PieceQ.modelOK_of (c := s0_516) lemma_3_4_i_qrh_holds hRS rfl s0_516_ok sig0_516_check rfl gm0_516_one_top
    gm0_516_one_primes gm0_516_lam_top gm0_516_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_109 : PieceQ :=
  { qp := s0_516.qp, S := s0_516.S, wl := 40729205548732451773, wh := 40729205548740840618, wbl := 0, wbh := 4194306,
    b := 19596337350399101757292544, b' := 25334566854525579660623872, rJa := 254371137202224616, rJb := 32, rb := 3, r2 := 4643999908365879338,
    k := 13866, cn := 36893488147419103232, lamn := 9643622834306977628160,
    lg1 := gm0_516_one.lgs.getD 0 0, lgm1 := gm0_516_one.lgs.getD 1 0,
    lgl := gm0_516_lam.lgs.getD 0 0, lgml := gm0_516_lam.lgs.getD 1 0, sg := sig0_516.ts.sum,
    Sm := 3275254417977680852, lE := (17318319735089015366378807 : ℤ), i := 13866, lV := (229711316778174423714 : ℤ), ly := (345172517771669464004 : ℤ), ln2 := (188717835767842987635 : ℤ),
    li := (188716505457842885104 : ℤ), la := (181255747497542130093 : ℤ), llh := (115461200993545371939 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_109_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_109.pr.N pq9_109.pr.δ θ ≤ fx P pq9_109.S :=
  PieceQ.S_of hRS rfl rfl s0_516_ok
theorem pq9_109_K (hRS : Inputs.PsiBoundRS62) : pq9_109.ModelOK :=
  PieceQ.modelOK_of (c := s0_516) lemma_3_4_i_qrh_holds hRS rfl s0_516_ok sig0_516_check rfl gm0_516_one_top
    gm0_516_one_primes gm0_516_lam_top gm0_516_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_110 : PieceQ :=
  { qp := s0_528.qp, S := s0_528.S, wl := 40329612134716642414, wh := 40329612134725031254, wbl := 0, wbh := 4194306,
    b := 25334566854525579660623872, b' := 27434872290558739883229184, rJa := 241886282692529331, rJb := 32, rb := 3, r2 := 4643999908365879338,
    k := 17618, cn := 36893488147419103232, lamn := 17826093194490633256960,
    lg1 := gm0_528_one.lgs.getD 0 0, lgm1 := gm0_528_one.lgs.getD 1 0,
    lgl := gm0_528_lam.lgs.getD 2 0, lgml := gm0_528_lam.lgs.getD 3 0, sg := sig0_528.ts.sum,
    Sm := 3269327526710599591, lE := (22870347808340864863859259 : ℤ), i := 17618, lV := (235638329641767542785 : ℤ), ly := (362432591176647860941 : ℤ), ln2 := (193135202833024118337 : ℤ),
    li := (193134155823148846152 : ℤ), la := (185749480352990173968 : ℤ), llh := (126794261534930649805 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_110_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_110.pr.N pq9_110.pr.δ θ ≤ fx P pq9_110.S :=
  PieceQ.S_of hRS rfl rfl s0_528_ok
theorem pq9_110_K (hRS : Inputs.PsiBoundRS62) : pq9_110.ModelOK :=
  PieceQ.modelOK_of (c := s0_528) lemma_3_4_i_qrh_holds hRS rfl s0_528_ok sig0_528_check rfl gm0_528_one_top
    gm0_528_one_primes gm0_528_lam_top gm0_528_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_111 : PieceQ :=
  { qp := s0_528.qp, S := s0_528.S, wl := 40329612134716642414, wh := 40329612134725031254, wbl := 0, wbh := 4194306,
    b := 27434872290558739883229184, b' := 32934936910883255276797952, rJa := 241886282692529331, rJb := 32, rb := 3, r2 := 4643999908365879338,
    k := 19366, cn := 36893488147419103232, lamn := 7991473797757094854656,
    lg1 := gm0_528_one.lgs.getD 0 0, lgm1 := gm0_528_one.lgs.getD 1 0,
    lgl := gm0_528_lam.lgs.getD 0 0, lgml := gm0_528_lam.lgs.getD 1 0, sg := sig0_528.ts.sum,
    Sm := 3269327526710599591, lE := (24527051744322588239092975 : ℤ), i := 19366, lV := (235638329641767542785 : ℤ), ly := (347632988002866848768 : ℤ), ln2 := (194880130558454726293 : ℤ),
    li := (194879178050596931842 : ℤ), la := (187494502580438259659 : ℤ), llh := (111994658361149637633 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_111_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_111.pr.N pq9_111.pr.δ θ ≤ fx P pq9_111.S :=
  PieceQ.S_of hRS rfl rfl s0_528_ok
theorem pq9_111_K (hRS : Inputs.PsiBoundRS62) : pq9_111.ModelOK :=
  PieceQ.modelOK_of (c := s0_528) lemma_3_4_i_qrh_holds hRS rfl s0_528_ok sig0_528_check rfl gm0_528_one_top
    gm0_528_one_primes gm0_528_lam_top gm0_528_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_112 : PieceQ :=
  { qp := s0_536.qp, S := s0_536.S, wl := 40068531563734493191, wh := 40068531563742882028, wbl := 0, wbh := 4194306,
    b := 32934936910883255276797952, b' := 38408821206782233259540480, rJa := 234047670145896995, rJb := 31, rb := 3, r2 := 4643999908365879338,
    k := 22316, cn := 36893488147419103232, lamn := 14902293308729072812032,
    lg1 := gm0_536_one.lgs.getD 0 0, lgm1 := gm0_536_one.lgs.getD 1 0,
    lgl := gm0_536_lam.lgs.getD 0 0, lgml := gm0_536_lam.lgs.getD 1 0, sg := sig0_536.ts.sum,
    Sm := 3265550421919641122, lE := (29123504873942320273602301 : ℤ), i := 22316, lV := (239601776320135745489 : ℤ), ly := (363091337240963650246 : ℤ), ln2 := (197495475495583870201 : ℤ),
    li := (197494648898970244467 : ℤ), la := (190158613074744064570 : ℤ), llh := (123489560920878236407 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_112_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_112.pr.N pq9_112.pr.δ θ ≤ fx P pq9_112.S :=
  PieceQ.S_of hRS rfl rfl s0_536_ok
theorem pq9_112_K (hRS : Inputs.PsiBoundRS62) : pq9_112.ModelOK :=
  PieceQ.modelOK_of (c := s0_536) lemma_3_4_i_qrh_holds hRS rfl s0_536_ok sig0_536_check rfl gm0_536_one_top
    gm0_536_one_primes gm0_536_lam_top gm0_536_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_113 : PieceQ :=
  { qp := s0_540.qp, S := s0_540.S, wl := 39939538192750314393, wh := 39939538192758703238, wbl := 0, wbh := 4194306,
    b := 38408821206782233259540480, b' := 42815417984148231430340608, rJa := 230264905927712200, rJb := 31, rb := 3, r2 := 4643999908365879338,
    k := 27110, cn := 36893488147419103232, lamn := 9295715275581051371520,
    lg1 := gm0_540_one.lgs.getD 0 0, lgm1 := gm0_540_one.lgs.getD 1 0,
    lgl := gm0_540_lam.lgs.getD 0 0, lgml := gm0_540_lam.lgs.getD 1 0, sg := sig0_540.ts.sum,
    Sm := 3263713308418307645, lE := (34801532820833932777666838 : ℤ), i := 27110, lV := (241587019756904885674 : ℤ), ly := (356370426872015891526 : ℤ), ln2 := (201085042730346371561 : ℤ),
    li := (201084362302351088419 : ℤ), la := (193772050250337436531 : ℤ), llh := (114783407115161337502 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_113_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_113.pr.N pq9_113.pr.δ θ ≤ fx P pq9_113.S :=
  PieceQ.S_of hRS rfl rfl s0_540_ok
theorem pq9_113_K (hRS : Inputs.PsiBoundRS62) : pq9_113.ModelOK :=
  PieceQ.modelOK_of (c := s0_540) lemma_3_4_i_qrh_holds hRS rfl s0_540_ok sig0_540_check rfl gm0_540_one_top
    gm0_540_one_primes gm0_540_lam_top gm0_540_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_114 : PieceQ :=
  { qp := s0_544.qp, S := s0_544.S, wl := 39811555764769359555, wh := 39811555764777748389, wbl := 0, wbh := 4194306,
    b := 42815417984148231430340608, b' := 53772349689495122268389376, rJa := 226569496366558967, rJb := 31, rb := 3, r2 := 4643999908365879338,
    k := 27110, cn := 36893488147419103232, lamn := 17780444314888411545600,
    lg1 := gm0_544_one.lgs.getD 0 0, lgm1 := gm0_544_one.lgs.getD 1 0,
    lgl := gm0_544_lam.lgs.getD 0 0, lgml := gm0_544_lam.lgs.getD 1 0, sg := sig0_544.ts.sum,
    Sm := 3261928895713361892, lE := (35965728010823004651593341 : ℤ), i := 27110, lV := (243574748401331688113 : ℤ), ly := (370321711113044987519 : ℤ), ln2 := (201085042730346371561 : ℤ),
    li := (201084362302351088419 : ℤ), la := (193795386799955441594 : ℤ), llh := (126746962711763631056 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_114_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_114.pr.N pq9_114.pr.δ θ ≤ fx P pq9_114.S :=
  PieceQ.S_of hRS rfl rfl s0_544_ok
theorem pq9_114_K (hRS : Inputs.PsiBoundRS62) : pq9_114.ModelOK :=
  PieceQ.modelOK_of (c := s0_544) lemma_3_4_i_qrh_holds hRS rfl s0_544_ok sig0_544_check rfl gm0_544_one_top
    gm0_544_one_primes gm0_544_lam_top gm0_544_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_115 : PieceQ :=
  { qp := s0_556.qp, S := s0_556.S, wl := 39433527438648596435, wh := 39433527438656985264, wbl := 0, wbh := 4194306,
    b := 53772349689495122268389376, b' := 55660043379392703436423168, rJa := 215981609661875713, rJb := 30, rb := 3, r2 := 4643999908365879338,
    k := 36056, cn := 36893488147419103232, lamn := 24563742001271599529984,
    lg1 := gm0_556_one.lgs.getD 0 0, lgm1 := gm0_556_one.lgs.getD 1 0,
    lgl := gm0_556_lam.lgs.getD 2 0, lgml := gm0_556_lam.lgs.getD 3 0, sg := sig0_556.ts.sum,
    Sm := 3256685163019113458, lE := (49113288879768563293170275 : ℤ), i := 36056, lV := (249550783218072572207 : ℤ), ly := (382259221420749343876 : ℤ), ln2 := (206345343388056879575 : ℤ),
    li := (206344831781470964787 : ℤ), la := (199123645904418572136 : ℤ), llh := (132708438202727103318 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_115_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_115.pr.N pq9_115.pr.δ θ ≤ fx P pq9_115.S :=
  PieceQ.S_of hRS rfl rfl s0_556_ok
theorem pq9_115_K (hRS : Inputs.PsiBoundRS62) : pq9_115.ModelOK :=
  PieceQ.modelOK_of (c := s0_556) lemma_3_4_i_qrh_holds hRS rfl s0_556_ok sig0_556_check rfl gm0_556_one_top
    gm0_556_one_primes gm0_556_lam_top gm0_556_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_116 : PieceQ :=
  { qp := s0_556.qp, S := s0_556.S, wl := 39433527438648596435, wh := 39433527438656985264, wbl := 0, wbh := 4194306,
    b := 55660043379392703436423168, b' := 72358056393210512749363200, rJa := 215981609661875713, rJb := 30, rb := 3, r2 := 4643999908365879338,
    k := 37860, cn := 36893488147419103232, lamn := 15410662426850636070912,
    lg1 := gm0_556_one.lgs.getD 0 0, lgm1 := gm0_556_one.lgs.getD 1 0,
    lgl := gm0_556_lam.lgs.getD 0 0, lgml := gm0_556_lam.lgs.getD 1 0, sg := sig0_556.ts.sum,
    Sm := 3256685163019113458, lE := (50912019333853859403807861 : ℤ), i := 37860, lV := (249550783218072572207 : ℤ), ly := (373659131328798249116 : ℤ), ln2 := (207245923374584185182 : ℤ),
    li := (207245436145339870015 : ℤ), la := (200024250268287477364 : ℤ), llh := (124108348110776008559 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_116_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_116.pr.N pq9_116.pr.δ θ ≤ fx P pq9_116.S :=
  PieceQ.S_of hRS rfl rfl s0_556_ok
theorem pq9_116_K (hRS : Inputs.PsiBoundRS62) : pq9_116.ModelOK :=
  PieceQ.modelOK_of (c := s0_556) lemma_3_4_i_qrh_holds hRS rfl s0_556_ok sig0_556_check rfl gm0_556_one_top
    gm0_556_one_primes gm0_556_lam_top gm0_556_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_117 : PieceQ :=
  { qp := s0_560.qp, S := s0_560.S, wl := 39309443663380343041, wh := 39309443663388731877, wbl := 0, wbh := 4194306,
    b := 72358056393210512749363200, b' := 75281289565293169457758208, rJa := 212610301846714712, rJb := 30, rb := 3, r2 := 4643999908365879338,
    k := 39663, cn := 36893488147419103232, lamn := 27448304259059830226944,
    lg1 := gm0_560_one.lgs.getD 0 0, lgm1 := gm0_560_one.lgs.getD 1 0,
    lgl := gm0_560_lam.lgs.getD 0 0, lgml := gm0_560_lam.lgs.getD 1 0, sg := sig0_560.ts.sum,
    Sm := 3254996568733940770, lE := (54499796906828511826030143 : ℤ), i := 39663, lV := (251547172750424767959 : ℤ), ly := (386303807128141265595 : ℤ), ln2 := (208104110490238607223 : ℤ),
    li := (208103645409175569407 : ℤ), la := (200904341326400425421 : ℤ), llh := (134756634377766829286 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_117_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_117.pr.N pq9_117.pr.δ θ ≤ fx P pq9_117.S :=
  PieceQ.S_of hRS rfl rfl s0_560_ok
theorem pq9_117_K (hRS : Inputs.PsiBoundRS62) : pq9_117.ModelOK :=
  PieceQ.modelOK_of (c := s0_560) lemma_3_4_i_qrh_holds hRS rfl s0_560_ok sig0_560_check rfl gm0_560_one_top
    gm0_560_one_primes gm0_560_lam_top gm0_560_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_118 : PieceQ :=
  { qp := s0_564.qp, S := s0_564.S, wl := 39186299820810325148, wh := 39186299820818713974, wbl := 0, wbh := 4194306,
    b := 75281289565293169457758208, b' := 94065473311173666574172160, rJa := 209314145157045597, rJb := 30, rb := 3, r2 := 4643999908365879338,
    k := 50477, cn := 36893488147419103232, lamn := 10885256863843084140544,
    lg1 := gm0_564_one.lgs.getD 0 0, lgm1 := gm0_564_one.lgs.getD 1 0,
    lgl := gm0_564_lam.lgs.getD 0 0, lgml := gm0_564_lam.lgs.getD 1 0, sg := sig0_564.ts.sum,
    Sm := 3253336414824117548, lE := (67404934389416159748929015 : ℤ), i := 50477, lV := (253545697960042961302 : ℤ), ly := (371241029169028912473 : ℤ), ln2 := (212551502842371534084 : ℤ),
    li := (212551137397522233525 : ℤ), la := (205373370827483235017 : ℤ), llh := (117695331209036282820 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_118_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_118.pr.N pq9_118.pr.δ θ ≤ fx P pq9_118.S :=
  PieceQ.S_of hRS rfl rfl s0_564_ok
theorem pq9_118_K (hRS : Inputs.PsiBoundRS62) : pq9_118.ModelOK :=
  PieceQ.modelOK_of (c := s0_564) lemma_3_4_i_qrh_holds hRS rfl s0_564_ok sig0_564_check rfl gm0_564_one_top
    gm0_564_one_primes gm0_564_lam_top gm0_564_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_119 : PieceQ :=
  { qp := s0_576.qp, S := s0_576.S, wl := 38822376250705668929, wh := 38822376250714057760, wbl := 0, wbh := 4194306,
    b := 94065473311173666574172160, b' := 105393805391410423496966144, rJa := 199855154435730675, rJb := 29, rb := 3, r2 := 4643999908365879338,
    k := 61078, cn := 36893488147419103232, lamn := 27723966197323681234944,
    lg1 := gm0_576_one.lgs.getD 0 0, lgm1 := gm0_576_one.lgs.getD 1 0,
    lgl := gm0_576_lam.lgs.getD 0 0, lgml := gm0_576_lam.lgs.getD 1 0, sg := sig0_576.ts.sum,
    Sm := 3248519788276404805, lE := (85734386756789138673944180 : ℤ), i := 61078, lV := (259553782250551836642 : ℤ), ly := (394494752255527714512 : ℤ), ln2 := (216068015081255492441 : ℤ),
    li := (216067713064309682259 : ℤ), la := (208952567688928876402 : ℤ), llh := (134940970005026209519 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_119_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_119.pr.N pq9_119.pr.δ θ ≤ fx P pq9_119.S :=
  PieceQ.S_of hRS rfl rfl s0_576_ok
theorem pq9_119_K (hRS : Inputs.PsiBoundRS62) : pq9_119.ModelOK :=
  PieceQ.modelOK_of (c := s0_576) lemma_3_4_i_qrh_holds hRS rfl s0_576_ok sig0_576_check rfl gm0_576_one_top
    gm0_576_one_primes gm0_576_lam_top gm0_576_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_120 : PieceQ :=
  { qp := s0_580.qp, S := s0_580.S, wl := 38702861869739643741, wh := 38702861869748032562, wbl := 0, wbh := 4194306,
    b := 105393805391410423496966144, b' := 122285115304525775136358400, rJa := 196838551374410797, rJb := 29, rb := 3, r2 := 4643999908365879338,
    k := 67136, cn := 36893488147419103232, lamn := 31638970510809482919936,
    lg1 := gm0_580_one.lgs.getD 0 0, lgm1 := gm0_580_one.lgs.getD 1 0,
    lgl := gm0_580_lam.lgs.getD 0 0, lgml := gm0_580_lam.lgs.getD 1 0, sg := sig0_580.ts.sum,
    Sm := 3246966702746068186, lE := (95077568654158267558310103 : ℤ), i := 67136, lV := (261560548141342346201 : ℤ), ly := (398938192105088748365 : ℤ), ln2 := (217812472009230658727 : ℤ),
    li := (217812197244507723760 : ℤ), la := (210717285531676570387 : ℤ), llh := (137377643963796733813 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_120_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_120.pr.N pq9_120.pr.δ θ ≤ fx P pq9_120.S :=
  PieceQ.S_of hRS rfl rfl s0_580_ok
theorem pq9_120_K (hRS : Inputs.PsiBoundRS62) : pq9_120.ModelOK :=
  PieceQ.modelOK_of (c := s0_580) lemma_3_4_i_qrh_holds hRS rfl s0_580_ok sig0_580_check rfl gm0_580_one_top
    gm0_580_one_primes gm0_580_lam_top gm0_580_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_121 : PieceQ :=
  { qp := s0_584.qp, S := s0_584.S, wl := 38584223629882302603, wh := 38584223629890691423, wbl := 0, wbh := 4194306,
    b := 122285115304525775136358400, b' := 147551327547974586023804928, rJa := 193886939543151097, rJb := 29, rb := 3, r2 := 4643999908365879338,
    k := 73850, cn := 36893488147419103232, lamn := 36150456459338759274496,
    lg1 := gm0_584_one.lgs.getD 0 0, lgm1 := gm0_584_one.lgs.getD 1 0,
    lgl := gm0_584_lam.lgs.getD 0 0, lgml := gm0_584_lam.lgs.getD 1 0, sg := sig0_584.ts.sum,
    Sm := 3245460874693593239, lE := (105497572537229773248895034 : ℤ), i := 73850, lV := (263569516093323173997 : ℤ), ly := (403406110498918638397 : ℤ), ln2 := (219570709438832673604 : ℤ),
    li := (219570459653907778312 : ℤ), la := (212495471149583291032 : ℤ), llh := (139836594405645796049 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_121_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_121.pr.N pq9_121.pr.δ θ ≤ fx P pq9_121.S :=
  PieceQ.S_of hRS rfl rfl s0_584_ok
theorem pq9_121_K (hRS : Inputs.PsiBoundRS62) : pq9_121.ModelOK :=
  PieceQ.modelOK_of (c := s0_584) lemma_3_4_i_qrh_holds hRS rfl s0_584_ok sig0_584_check rfl gm0_584_one_top
    gm0_584_one_primes gm0_584_lam_top gm0_584_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_122 : PieceQ :=
  { qp := s0_592.qp, S := s0_592.S, wl := 38349527904386685317, wh := 38349527904395074134, wbl := 0, wbh := 4194306,
    b := 147551327547974586023804928, b' := 158970649895883507677265920, rJa := 188171459631934462, rJb := 28, rb := 3, r2 := 4643999908365879338,
    k := 93988, cn := 36893488147419103232, lamn := 29690315790027895865344,
    lg1 := gm0_592_one.lgs.getD 0 0, lgm1 := gm0_592_one.lgs.getD 1 0,
    lgl := gm0_592_lam.lgs.getD 2 0, lgml := gm0_592_lam.lgs.getD 3 0, sg := sig0_592.ts.sum,
    Sm := 3242474134484796658, lE := (134798365305675532138711079 : ℤ), i := 93988, lV := (267592841883501494850 : ℤ), ly := (403797850679433624931 : ℤ), ln2 := (224018739712485148010 : ℤ),
    li := (224018543446549207413 : ℤ), la := (216982505376299306994 : ℤ), llh := (136205008795982461730 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_122_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_122.pr.N pq9_122.pr.δ θ ≤ fx P pq9_122.S :=
  PieceQ.S_of hRS rfl rfl s0_592_ok
theorem pq9_122_K (hRS : Inputs.PsiBoundRS62) : pq9_122.ModelOK :=
  PieceQ.modelOK_of (c := s0_592) lemma_3_4_i_qrh_holds hRS rfl s0_592_ok sig0_592_check rfl gm0_592_one_top
    gm0_592_one_primes gm0_592_lam_top gm0_592_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_123 : PieceQ :=
  { qp := s0_592.qp, S := s0_592.S, wl := 38349527904386685317, wh := 38349527904395074134, wbl := 0, wbh := 4194306,
    b := 158970649895883507677265920, b' := 206571858567164423869300736, rJa := 188171459631934462, rJb := 28, rb := 3, r2 := 4643999908365879338,
    k := 98689, cn := 36893488147419103232, lamn := 20479165901632740261888,
    lg1 := gm0_592_one.lgs.getD 0 0, lgm1 := gm0_592_one.lgs.getD 1 0,
    lgl := gm0_592_lam.lgs.getD 0 0, lgml := gm0_592_lam.lgs.getD 1 0, sg := sig0_592.ts.sum,
    Sm := 3242474134484796658, lE := (139788248041355580678969668 : ℤ), i := 98689, lV := (267592841883501494850 : ℤ), ly := (396946492833006043666 : ℤ), ln2 := (224919049106371443342 : ℤ),
    li := (224918862189417133135 : ℤ), la := (217882824119167232716 : ℤ), llh := (129353650949554880465 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_123_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_123.pr.N pq9_123.pr.δ θ ≤ fx P pq9_123.S :=
  PieceQ.S_of hRS rfl rfl s0_592_ok
theorem pq9_123_K (hRS : Inputs.PsiBoundRS62) : pq9_123.ModelOK :=
  PieceQ.modelOK_of (c := s0_592) lemma_3_4_i_qrh_holds hRS rfl s0_592_ok sig0_592_check rfl gm0_592_one_top
    gm0_592_one_primes gm0_592_lam_top gm0_592_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_124 : PieceQ :=
  { qp := s0_604.qp, S := s0_604.S, wl := 38003763701496490800, wh := 38003763701504879613, wbl := 0, wbh := 4194306,
    b := 206571858567164423869300736, b' := 206661844864648577160314880, rJa := 180042085925159568, rJb := 28, rb := 3, r2 := 4643999908365879338,
    k := 125004, cn := 36893488147419103232, lamn := 42946148109160477097984,
    lg1 := gm0_604_one.lgs.getD 0 0, lgm1 := gm0_604_one.lgs.getD 1 0,
    lgl := gm0_604_lam.lgs.getD 2 0, lgml := gm0_604_lam.lgs.getD 3 0, sg := sig0_604.ts.sum,
    Sm := 3238172348850191782, lE := (184014528875946851621991585 : ℤ), i := 125004, lV := (273642079184918196137 : ℤ), ly := (416656261503563788611 : ℤ), ln2 := (229279308074983072224 : ℤ),
    li := (229279160506376507238 : ℤ), la := (222299391061538085766 : ℤ), llh := (143014182318695924123 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_124_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_124.pr.N pq9_124.pr.δ θ ≤ fx P pq9_124.S :=
  PieceQ.S_of hRS rfl rfl s0_604_ok
theorem pq9_124_K (hRS : Inputs.PsiBoundRS62) : pq9_124.ModelOK :=
  PieceQ.modelOK_of (c := s0_604) lemma_3_4_i_qrh_holds hRS rfl s0_604_ok sig0_604_check rfl gm0_604_one_top
    gm0_604_one_primes gm0_604_lam_top gm0_604_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_125 : PieceQ :=
  { qp := s0_604.qp, S := s0_604.S, wl := 38003763701496490800, wh := 38003763701504879613, wbl := 0, wbh := 4194306,
    b := 206661844864648577160314880, b' := 268660398324043167488278528, rJa := 180042085925159568, rJb := 28, rb := 3, r2 := 4643999908365879338,
    k := 131584, cn := 36893488147419103232, lamn := 27669686005880177295360,
    lg1 := gm0_604_one.lgs.getD 0 0, lgm1 := gm0_604_one.lgs.getD 1 0,
    lgl := gm0_604_lam.lgs.getD 0 0, lgml := gm0_604_lam.lgs.getD 1 0, sg := sig0_604.ts.sum,
    Sm := 3238172348850191782, lE := (191135677990849091729702555 : ℤ), i := 131584, lV := (273642079184918196137 : ℤ), ly := (408546897281489891757 : ℤ), ln2 := (230225613024953046689 : ℤ),
    li := (230225472835647630359 : ℤ), la := (223245703390809208888 : ℤ), llh := (134904818096622027269 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_125_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_125.pr.N pq9_125.pr.δ θ ≤ fx P pq9_125.S :=
  PieceQ.S_of hRS rfl rfl s0_604_ok
theorem pq9_125_K (hRS : Inputs.PsiBoundRS62) : pq9_125.ModelOK :=
  PieceQ.modelOK_of (c := s0_604) lemma_3_4_i_qrh_holds hRS rfl s0_604_ok sig0_604_check rfl gm0_604_one_top
    gm0_604_one_primes gm0_604_lam_top gm0_604_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_126 : PieceQ :=
  { qp := s0_612.qp, S := s0_612.S, wl := 37777311622894265909, wh := 37777311622902654719, wbl := 0, wbh := 4194306,
    b := 268660398324043167488278528, b' := 349258517821256158966448128, rJa := 174899877064154405, rJb := 27, rb := 3, r2 := 4643999908365879338,
    k := 151979, cn := 36893488147419103232, lamn := 54524274270948298850304,
    lg1 := gm0_612_one.lgs.getD 0 0, lgm1 := gm0_612_one.lgs.getD 1 0,
    lgl := gm0_612_lam.lgs.getD 0 0, lgml := gm0_612_lam.lgs.getD 1 0, sg := sig0_612.ts.sum,
    Sm := 3235414687324208117, lE := (227330114032346368897944005 : ℤ), i := 151979, lV := (277684105612526415696 : ℤ), ly := (425101508045719301289 : ℤ), ln2 := (232883713262465368883 : ℤ),
    li := (232883591885970682494 : ℤ), la := (225939965360756256435 : ℤ), llh := (147417402433243217242 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_126_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_126.pr.N pq9_126.pr.δ θ ≤ fx P pq9_126.S :=
  PieceQ.S_of hRS rfl rfl s0_612_ok
theorem pq9_126_K (hRS : Inputs.PsiBoundRS62) : pq9_126.ModelOK :=
  PieceQ.modelOK_of (c := s0_612) lemma_3_4_i_qrh_holds hRS rfl s0_612_ok sig0_612_check rfl gm0_612_one_top
    gm0_612_one_primes gm0_612_lam_top gm0_612_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_127 : PieceQ :=
  { qp := s0_612.qp, S := s0_612.S, wl := 37777311622894265909, wh := 37777311622902654719, wbl := 0, wbh := 4194306,
    b := 349258517821256158966448128, b' := 413143717134328847738601472, rJa := 174899877064154405, rJb := 27, rb := 3, r2 := 4643999908365879338,
    k := 151979, cn := 36893488147419103232, lamn := 54524274270948298850304,
    lg1 := gm0_612_one.lgs.getD 0 0, lgm1 := gm0_612_one.lgs.getD 1 0,
    lgl := gm0_612_lam.lgs.getD 0 0, lgml := gm0_612_lam.lgs.getD 1 0, sg := sig0_612.ts.sum,
    Sm := 3235414687324208117, lE := (227330114032346368897944005 : ℤ), i := 151979, lV := (277684105612526415696 : ℤ), ly := (425101508045719301289 : ℤ), ln2 := (232883713262465368883 : ℤ),
    li := (232883591885970682494 : ℤ), la := (225939965360756256435 : ℤ), llh := (147417402433243217242 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_127_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_127.pr.N pq9_127.pr.δ θ ≤ fx P pq9_127.S :=
  PieceQ.S_of hRS rfl rfl s0_612_ok
theorem pq9_127_K (hRS : Inputs.PsiBoundRS62) : pq9_127.ModelOK :=
  PieceQ.modelOK_of (c := s0_612) lemma_3_4_i_qrh_holds hRS rfl s0_612_ok sig0_612_check rfl gm0_612_one_top
    gm0_612_one_primes gm0_612_lam_top gm0_612_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_128 : PieceQ :=
  { qp := s0_628.qp, S := s0_628.S, wl := 37333768654446339222, wh := 37333768654454728027, wbl := 0, wbh := 4194306,
    b := 413143717134328847738601472, b' := 454036073167633013528330240, rJa := 165229077594663884, rJb := 27, rb := 3, r2 := 4643999908365879338,
    k := 236849, cn := 36893488147419103232, lamn := 53695655855272188968960,
    lg1 := gm0_628_one.lgs.getD 0 0, lgm1 := gm0_628_one.lgs.getD 1 0,
    lgl := gm0_628_lam.lgs.getD 0 0, lgml := gm0_628_lam.lgs.getD 1 0, sg := sig0_628.ts.sum,
    Sm := 3230169108952201396, lE := (360670700500972396482563886 : ℤ), i := 236849, lV := (285789604607518405684 : ℤ), ly := (432924515441428052163 : ℤ), ln2 := (241068129552851538938 : ℤ),
    li := (241068051669064043561 : ℤ), la := (234193619111892515014 : ℤ), llh := (147134910833959978129 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_128_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_128.pr.N pq9_128.pr.δ θ ≤ fx P pq9_128.S :=
  PieceQ.S_of hRS rfl rfl s0_628_ok
theorem pq9_128_K (hRS : Inputs.PsiBoundRS62) : pq9_128.ModelOK :=
  PieceQ.modelOK_of (c := s0_628) lemma_3_4_i_qrh_holds hRS rfl s0_628_ok sig0_628_check rfl gm0_628_one_top
    gm0_628_one_primes gm0_628_lam_top gm0_628_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_129 : PieceQ :=
  { qp := s0_632.qp, S := s0_632.S, wl := 37224775063179298836, wh := 37224775063187687649, wbl := 0, wbh := 4194306,
    b := 454036073167633013528330240, b' := 590246895117922951946567680, rJa := 162931455643465154, rJb := 26, rb := 3, r2 := 4643999908365879338,
    k := 260536, cn := 36893488147419103232, lamn := 61649376507830017720320,
    lg1 := gm0_632_one.lgs.getD 0 0, lgm1 := gm0_632_one.lgs.getD 1 0,
    lgl := gm0_632_lam.lgs.getD 0 0, lgml := gm0_632_lam.lgs.getD 1 0, sg := sig0_632.ts.sum,
    Sm := 3228900264207680180, lE := (400152940317814587252774038 : ℤ), i := 260536, lV := (287820190343822913951 : ℤ), ly := (437503168649921933581 : ℤ), ln2 := (242826433653426065615 : ℤ),
    li := (242826362850543047007 : ℤ), la := (235968615362002915844 : ℤ), llh := (149682978306149351280 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_129_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_129.pr.N pq9_129.pr.δ θ ≤ fx P pq9_129.S :=
  PieceQ.S_of hRS rfl rfl s0_632_ok
theorem pq9_129_K (hRS : Inputs.PsiBoundRS62) : pq9_129.ModelOK :=
  PieceQ.modelOK_of (c := s0_632) lemma_3_4_i_qrh_holds hRS rfl s0_632_ok sig0_632_check rfl gm0_632_one_top
    gm0_632_one_primes gm0_632_lam_top gm0_632_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_130 : PieceQ :=
  { qp := s0_636.qp, S := s0_636.S, wl := 37116519169090007247, wh := 37116519169098396058, wbl := 0, wbh := 4194306,
    b := 590246895117922951946567680, b' := 767320963653299871890276352, rJa := 160679375223846447, rJb := 26, rb := 3, r2 := 4643999908365879338,
    k := 286589, cn := 36893488147419103232, lamn := 70867020078842623557632,
    lg1 := gm0_636_one.lgs.getD 0 0, lgm1 := gm0_636_one.lgs.getD 1 0,
    lgl := gm0_636_lam.lgs.getD 0 0, lgml := gm0_636_lam.lgs.getD 1 0, sg := sig0_636.ts.sum,
    Sm := 3227650516179915306, lE := (443958390681938834502243964 : ℤ), i := 286589, lV := (289852448401657078149 : ℤ), ly := (442105833807520310335 : ℤ), ln2 := (244584551091525674550 : ℤ),
    li := (244584486725125449210 : ℤ), la := (237743188383020545072 : ℤ), llh := (152253385405913563835 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_130_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_130.pr.N pq9_130.pr.δ θ ≤ fx P pq9_130.S :=
  PieceQ.S_of hRS rfl rfl s0_636_ok
theorem pq9_130_K (hRS : Inputs.PsiBoundRS62) : pq9_130.ModelOK :=
  PieceQ.modelOK_of (c := s0_636) lemma_3_4_i_qrh_holds hRS rfl s0_636_ok sig0_636_check rfl gm0_636_one_top
    gm0_636_one_primes gm0_636_lam_top gm0_636_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_131 : PieceQ :=
  { qp := s0_636.qp, S := s0_636.S, wl := 37116519169090007247, wh := 37116519169098396058, wbl := 0, wbh := 4194306,
    b := 767320963653299871890276352, b' := 826287434268657695477202944, rJa := 160679375223846447, rJb := 26, rb := 3, r2 := 4643999908365879338,
    k := 286589, cn := 36893488147419103232, lamn := 70867020078842623557632,
    lg1 := gm0_636_one.lgs.getD 0 0, lgm1 := gm0_636_one.lgs.getD 1 0,
    lgl := gm0_636_lam.lgs.getD 0 0, lgml := gm0_636_lam.lgs.getD 1 0, sg := sig0_636.ts.sum,
    Sm := 3227650516179915306, lE := (443958390681938834502243964 : ℤ), i := 286589, lV := (289852448401657078149 : ℤ), ly := (442105833807520310335 : ℤ), ln2 := (244584551091525674550 : ℤ),
    li := (244584486725125449210 : ℤ), la := (237743188383020545072 : ℤ), llh := (152253385405913563835 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_131_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_131.pr.N pq9_131.pr.δ θ ≤ fx P pq9_131.S :=
  PieceQ.S_of hRS rfl rfl s0_636_ok
theorem pq9_131_K (hRS : Inputs.PsiBoundRS62) : pq9_131.ModelOK :=
  PieceQ.modelOK_of (c := s0_636) lemma_3_4_i_qrh_holds hRS rfl s0_636_ok sig0_636_check rfl gm0_636_one_top
    gm0_636_one_primes gm0_636_lam_top gm0_636_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_132 : PieceQ :=
  { qp := s0_652.qp, S := s0_652.S, wl := 36690689819076568642, wh := 36690689819084957441, wbl := 0, wbh := 4194306,
    b := 826287434268657695477202944, b' := 997517252749289929664626688, rJa := 152103515152632545, rJb := 26, rb := 3, r2 := 4643999908365879338,
    k := 450016, cn := 36893488147419103232, lamn := 63164100721496884772864,
    lg1 := gm0_652_one.lgs.getD 0 0, lgm1 := gm0_652_one.lgs.getD 1 0,
    lgl := gm0_652_lam.lgs.getD 0 0, lgml := gm0_652_lam.lgs.getD 1 0, sg := sig0_652.ts.sum,
    Sm := 3222836125497466107, lE := (708246779322745918954524953 : ℤ), i := 450016, lV := (297997783581297838981 : ℤ), ly := (448128519652138289111 : ℤ), ln2 := (252908325906403886616 : ℤ),
    li := (252908284915175845714 : ℤ), la := (246130515078394912249 : ℤ), llh := (150130736070890781780 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_132_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_132.pr.N pq9_132.pr.δ θ ≤ fx P pq9_132.S :=
  PieceQ.S_of hRS rfl rfl s0_652_ok
theorem pq9_132_K (hRS : Inputs.PsiBoundRS62) : pq9_132.ModelOK :=
  PieceQ.modelOK_of (c := s0_652) lemma_3_4_i_qrh_holds hRS rfl s0_652_ok sig0_652_check rfl gm0_652_one_top
    gm0_652_one_primes gm0_652_lam_top gm0_652_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_133 : PieceQ :=
  { qp := s0_660.qp, S := s0_660.S, wl := 36481968442713002058, wh := 36481968442721390869, wbl := 0, wbh := 4194306,
    b := 997517252749289929664626688, b' := 1296772428574076949795700736, rJa := 148059986225319806, rJb := 25, rb := 3, r2 := 4643999908365879338,
    k := 544518, cn := 36893488147419103232, lamn := 88701949722795387650048,
    lg1 := gm0_660_one.lgs.getD 0 0, lgm1 := gm0_660_one.lgs.getD 1 0,
    lgl := gm0_660_lam.lgs.getD 0 0, lgml := gm0_660_lam.lgs.getD 1 0, sg := sig0_660.ts.sum,
    Sm := 3220532276791348419, lE := (871681372342038339491918954 : ℤ), i := 544518, lV := (302079950095338969461 : ℤ), ly := (458474199846119872717 : ℤ), ln2 := (256424597708316700725 : ℤ),
    li := (256424563831183411948 : ℤ), la := (249677257959025636190 : ℤ), llh := (156394249750831234905 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_133_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_133.pr.N pq9_133.pr.δ θ ≤ fx P pq9_133.S :=
  PieceQ.S_of hRS rfl rfl s0_660_ok
theorem pq9_133_K (hRS : Inputs.PsiBoundRS62) : pq9_133.ModelOK :=
  PieceQ.modelOK_of (c := s0_660) lemma_3_4_i_qrh_holds hRS rfl s0_660_ok sig0_660_check rfl gm0_660_one_top
    gm0_660_one_primes gm0_660_lam_top gm0_660_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_134 : PieceQ :=
  { qp := s0_664.qp, S := s0_664.S, wl := 36378626389973529609, wh := 36378626389981918412, wbl := 0, wbh := 4194306,
    b := 1296772428574076949795700736, b' := 1652574868537315390954405888, rJa := 146095784647520245, rJb := 25, rb := 3, r2 := 4643999908365879338,
    k := 598969, cn := 36893488147419103232, lamn := 102233089154571967660032,
    lg1 := gm0_664_one.lgs.getD 0 0, lgm1 := gm0_664_one.lgs.getD 1 0,
    lgl := gm0_664_lam.lgs.getD 0 0, lgml := gm0_664_lam.lgs.getD 1 0, sg := sig0_664.ts.sum,
    Sm := 3219405154060974685, lE := (967059015604061627307294773 : ℤ), i := 598969, lV := (304123340068110000687 : ℤ), ly := (463136539078379888989 : ℤ), ln2 := (258182732485108987059 : ℤ),
    li := (258182701687674433828 : ℤ), la := (251450317131482614569 : ℤ), llh := (159013199010320219951 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_134_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_134.pr.N pq9_134.pr.δ θ ≤ fx P pq9_134.S :=
  PieceQ.S_of hRS rfl rfl s0_664_ok
theorem pq9_134_K (hRS : Inputs.PsiBoundRS62) : pq9_134.ModelOK :=
  PieceQ.modelOK_of (c := s0_664) lemma_3_4_i_qrh_holds hRS rfl s0_664_ok sig0_664_check rfl gm0_664_one_top
    gm0_664_one_primes gm0_664_lam_top gm0_664_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_135 : PieceQ :=
  { qp := s0_680.qp, S := s0_680.S, wl := 35971860836849713876, wh := 35971860836858102667, wbl := 0, wbh := 4194306,
    b := 1652574868537315390954405888, b' := 1685804157146299979758829568, rJa := 138601089066472124, rJb := 25, rb := 3, r2 := 4643999908365879338,
    k := 935581, cn := 36893488147419103232, lamn := 105161814269468635824128,
    lg1 := gm0_680_one.lgs.getD 0 0, lgm1 := gm0_680_one.lgs.getD 1 0,
    lgl := gm0_680_lam.lgs.getD 2 0, lgml := gm0_680_lam.lgs.getD 3 0, sg := sig0_680.ts.sum,
    Sm := 3215073045089986413, lE := (1536508288090570272555354676 : ℤ), i := 935581, lV := (312312108458822574067 : ℤ), ly := (471846333139275258507 : ℤ), ln2 := (266409192336647727257 : ℤ),
    li := (266409172619805655449 : ℤ), la := (259734490350586853289 : ℤ), llh := (159534224680503016089 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_135_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_135.pr.N pq9_135.pr.δ θ ≤ fx P pq9_135.S :=
  PieceQ.S_of hRS rfl rfl s0_680_ok
theorem pq9_135_K (hRS : Inputs.PsiBoundRS62) : pq9_135.ModelOK :=
  PieceQ.modelOK_of (c := s0_680) lemma_3_4_i_qrh_holds hRS rfl s0_680_ok sig0_680_check rfl gm0_680_one_top
    gm0_680_one_primes gm0_680_lam_top gm0_680_lam_primes (t := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_136 : PieceQ :=
  { qp := s0_680.qp, S := s0_680.S, wl := 35971860836849713876, wh := 35971860836858102667, wbl := 0, wbh := 4194306,
    b := 1685804157146299979758829568, b' := 2191545404290189946198687744, rJa := 138601089066472124, rJb := 25, rb := 3, r2 := 4643999908365879338,
    k := 945031, cn := 36893488147419103232, lamn := 90385923853750020079616,
    lg1 := gm0_680_one.lgs.getD 0 0, lgm1 := gm0_680_one.lgs.getD 1 0,
    lgl := gm0_680_lam.lgs.getD 0 0, lgml := gm0_680_lam.lgs.getD 1 0, sg := sig0_680.ts.sum,
    Sm := 3215073045089986413, lE := (1548004668532791057733229152 : ℤ), i := 945031, lV := (312312108458822574067 : ℤ), ly := (469053280139918188377 : ℤ), ln2 := (266594582000594188099 : ℤ),
    li := (266594562480914300482 : ℤ), la := (259919880211695498322 : ℤ), llh := (156741171681145945959 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_136_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_136.pr.N pq9_136.pr.δ θ ≤ fx P pq9_136.S :=
  PieceQ.S_of hRS rfl rfl s0_680_ok
theorem pq9_136_K (hRS : Inputs.PsiBoundRS62) : pq9_136.ModelOK :=
  PieceQ.modelOK_of (c := s0_680) lemma_3_4_i_qrh_holds hRS rfl s0_680_ok sig0_680_check rfl gm0_680_one_top
    gm0_680_one_primes gm0_680_lam_top gm0_680_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_137 : PieceQ :=
  { qp := s0_688.qp, S := s0_688.S, wl := 35772331171874149765, wh := 35772331171882538555, wbl := 0, wbh := 4194306,
    b := 2191545404290189946198687744, b' := 2849009025577246847594921984, rJa := 135058887839031115, rJb := 24, rb := 3, r2 := 4643999908365879338,
    k := 1143489, cn := 36893488147419103232, lamn := 127946100359153328324608,
    lg1 := gm0_688_one.lgs.getD 0 0, lgm1 := gm0_688_one.lgs.getD 1 0,
    lgl := gm0_688_lam.lgs.getD 0 0, lgml := gm0_688_lam.lgs.getD 1 0, sg := sig0_688.ts.sum,
    Sm := 3212986420141685208, lE := (1905032992025683834239490826 : ℤ), i := 1143489, lV := (316415045772887881789 : ℤ), ly := (479566839889897061311 : ℤ), ln2 := (270110927638464011556 : ℤ),
    li := (270110911506522524932 : ℤ), la := (263463943489368224463 : ℤ), llh := (163151794117059511172 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_137_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_137.pr.N pq9_137.pr.δ θ ≤ fx P pq9_137.S :=
  PieceQ.S_of hRS rfl rfl s0_688_ok
theorem pq9_137_K (hRS : Inputs.PsiBoundRS62) : pq9_137.ModelOK :=
  PieceQ.modelOK_of (c := s0_688) lemma_3_4_i_qrh_holds hRS rfl s0_688_ok sig0_688_check rfl gm0_688_one_top
    gm0_688_one_primes gm0_688_lam_top gm0_688_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_138 : PieceQ :=
  { qp := s0_692.qp, S := s0_692.S, wl := 35673503442361121262, wh := 35673503442369510051, wbl := 0, wbh := 4194306,
    b := 2849009025577246847594921984, b' := 3305149737074630781908811776, rJa := 133336222638830111, rJb := 24, rb := 3, r2 := 4643999908365879338,
    k := 1257837, cn := 36893488147419103232, lamn := 153006923932743791280128,
    lg1 := gm0_692_one.lgs.getD 0 0, lgm1 := gm0_692_one.lgs.getD 1 0,
    lgl := gm0_692_lam.lgs.getD 0 0, lgml := gm0_692_lam.lgs.getD 1 0, sg := sig0_692.ts.sum,
    Sm := 3211963892990772920, lE := (2113382617543703274471222718 : ℤ), i := 1257837, lV := (318468637126266339020 : ℤ), ly := (484920075812866865203 : ℤ), ln2 := (271869075467502360415 : ℤ),
    li := (271869060802092983062 : ℤ), la := (265235677553707104913 : ℤ), llh := (166451438686650857832 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_138_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_138.pr.N pq9_138.pr.δ θ ≤ fx P pq9_138.S :=
  PieceQ.S_of hRS rfl rfl s0_692_ok
theorem pq9_138_K (hRS : Inputs.PsiBoundRS62) : pq9_138.ModelOK :=
  PieceQ.modelOK_of (c := s0_692) lemma_3_4_i_qrh_holds hRS rfl s0_692_ok sig0_692_check rfl gm0_692_one_top
    gm0_692_one_primes gm0_692_lam_top gm0_692_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_139 : PieceQ :=
  { qp := s0_704.qp, S := s0_704.S, wl := 35380682772791815635, wh := 35380682772800204428, wbl := 0, wbh := 4194306,
    b := 3305149737074630781908811776, b' := 3703711733250421231726886912, rJa := 128352900849853034, rJb := 24, rb := 3, r2 := 4643999908365879338,
    k := 1795560, cn := 36893488147419103232, lamn := 123260316791015947108352,
    lg1 := gm0_704_one.lgs.getD 0 0, lgm1 := gm0_704_one.lgs.getD 1 0,
    lgl := gm0_704_lam.lgs.getD 0 0, lgml := gm0_704_lam.lgs.getD 1 0, sg := sig0_704.ts.sum,
    Sm := 3208979693931455046, lE := (3038466680799792924188099314 : ℤ), i := 1795560, lV := (324637705293149302468 : ℤ), ly := (487101240898897406606 : ℤ), ln2 := (278434698426237733120 : ℤ),
    li := (278434688152741616060 : ℤ), la := (271841009002790757956 : ℤ), llh := (162463535605798435788 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_139_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_139.pr.N pq9_139.pr.δ θ ≤ fx P pq9_139.S :=
  PieceQ.S_of hRS rfl rfl s0_704_ok
theorem pq9_139_K (hRS : Inputs.PsiBoundRS62) : pq9_139.ModelOK :=
  PieceQ.modelOK_of (c := s0_704) lemma_3_4_i_qrh_holds hRS rfl s0_704_ok sig0_704_check rfl gm0_704_one_top
    gm0_704_one_primes gm0_704_lam_top gm0_704_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_140 : PieceQ :=
  { qp := s0_708.qp, S := s0_708.S, wl := 35284273574574494260, wh := 35284273574582883045, wbl := 0, wbh := 4194306,
    b := 3703711733250421231726886912, b' := 4814825253225547491293790208, rJa := 126750959886554373, rJb := 24, rb := 3, r2 := 4643999908365879338,
    k := 1975118, cn := 36893488147419103232, lamn := 151686770237530559217664,
    lg1 := gm0_708_one.lgs.getD 0 0, lgm1 := gm0_708_one.lgs.getD 1 0,
    lgl := gm0_708_lam.lgs.getD 0 0, lgml := gm0_708_lam.lgs.getD 1 0, sg := sig0_708.ts.sum,
    Sm := 3208013682791530967, lE := (3370511201833395006601815350 : ℤ), i := 1975118, lV := (326696773124694383416 : ℤ), ly := (492988361507811758969 : ℤ), ln2 := (280192878665881492369 : ℤ),
    li := (280192869326351838969 : ℤ), la := (273612085255491975874 : ℤ), llh := (166291588383167707202 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_140_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_140.pr.N pq9_140.pr.δ θ ≤ fx P pq9_140.S :=
  PieceQ.S_of hRS rfl rfl s0_708_ok
theorem pq9_140_K (hRS : Inputs.PsiBoundRS62) : pq9_140.ModelOK :=
  PieceQ.modelOK_of (c := s0_708) lemma_3_4_i_qrh_holds hRS rfl s0_708_ok sig0_708_check rfl gm0_708_one_top
    gm0_708_one_primes gm0_708_lam_top gm0_708_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_141 : PieceQ :=
  { qp := s0_716.qp, S := s0_716.S, wl := 35093211277450425766, wh := 35093211277458814549, wbl := 0, wbh := 4194306,
    b := 4814825253225547491293790208, b' := 6259272829193211848633090048, rJa := 123631737406125216, rJb := 23, rb := 3, r2 := 4643999908365879338,
    k := 2389891, cn := 36893488147419103232, lamn := 208530968489847234232320,
    lg1 := gm0_716_one.lgs.getD 0 0, lgm1 := gm0_716_one.lgs.getD 1 0,
    lgl := gm0_716_lam.lgs.getD 0 0, lgml := gm0_716_lam.lgs.getD 1 0, sg := sig0_716.ts.sum,
    Sm := 3206116735656844783, lE := (4147656354937892865275715110 : ℤ), i := 2389891, lV := (330818884116738306689 : ℤ), ly := (502981515663173873058 : ℤ), ln2 := (283709188294710142993 : ℤ),
    li := (283709180576090330230 : ℤ), la := (277153695293135545964 : ℤ), llh := (172162631546485898018 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_141_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_141.pr.N pq9_141.pr.δ θ ≤ fx P pq9_141.S :=
  PieceQ.S_of hRS rfl rfl s0_716_ok
theorem pq9_141_K (hRS : Inputs.PsiBoundRS62) : pq9_141.ModelOK :=
  PieceQ.modelOK_of (c := s0_716) lemma_3_4_i_qrh_holds hRS rfl s0_716_ok sig0_716_check rfl gm0_716_one_top
    gm0_716_one_primes gm0_716_lam_top gm0_716_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_142 : PieceQ :=
  { qp := s0_716.qp, S := s0_716.S, wl := 35093211277450425766, wh := 35093211277458814549, wbl := 0, wbh := 4194306,
    b := 6259272829193211848633090048, b' := 6610299474149261563817623552, rJa := 123631737406125216, rJb := 23, rb := 3, r2 := 4643999908365879338,
    k := 2389891, cn := 36893488147419103232, lamn := 208530968489847234232320,
    lg1 := gm0_716_one.lgs.getD 0 0, lgm1 := gm0_716_one.lgs.getD 1 0,
    lgl := gm0_716_lam.lgs.getD 0 0, lgml := gm0_716_lam.lgs.getD 1 0, sg := sig0_716.ts.sum,
    Sm := 3206116735656844783, lE := (4147656354937892865275715110 : ℤ), i := 2389891, lV := (330818884116738306689 : ℤ), ly := (502981515663173873058 : ℤ), ln2 := (283709188294710142993 : ℤ),
    li := (283709180576090330230 : ℤ), la := (277153695293135545964 : ℤ), llh := (172162631546485898018 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_142_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_142.pr.N pq9_142.pr.δ θ ≤ fx P pq9_142.S :=
  PieceQ.S_of hRS rfl rfl s0_716_ok
theorem pq9_142_K (hRS : Inputs.PsiBoundRS62) : pq9_142.ModelOK :=
  PieceQ.modelOK_of (c := s0_716) lemma_3_4_i_qrh_holds hRS rfl s0_716_ok sig0_716_check rfl gm0_716_one_top
    gm0_716_one_primes gm0_716_lam_top gm0_716_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_143 : PieceQ :=
  { qp := s0_728.qp, S := s0_728.S, wl := 34810910758119250176, wh := 34810910758127638956, wbl := 0, wbh := 4194306,
    b := 6610299474149261563817623552, b' := 8137054677951175513174179840, rJa := 119154971974363657, rJb := 23, rb := 3, r2 := 4643999908365879338,
    k := 3582145, cn := 36893488147419103232, lamn := 120571698277923604660224,
    lg1 := gm0_728_one.lgs.getD 0 0, lgm1 := gm0_728_one.lgs.getD 1 0,
    lgl := gm0_728_lam.lgs.getD 0 0, lgml := gm0_728_lam.lgs.getD 1 0, sg := sig0_728.ts.sum,
    Sm := 3203383194676878453, lE := (6184904710306380723029873793 : ℤ), i := 3582145, lV := (337012069863072147414 : ℤ), ly := (499068782207364147056 : ℤ), ln2 := (291174841764016931491 : ℤ),
    li := (291174836614414862885 : ℤ), la := (284656112490924423125 : ℤ), llh := (162056712344342331292 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_143_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_143.pr.N pq9_143.pr.δ θ ≤ fx P pq9_143.S :=
  PieceQ.S_of hRS rfl rfl s0_728_ok
theorem pq9_143_K (hRS : Inputs.PsiBoundRS62) : pq9_143.ModelOK :=
  PieceQ.modelOK_of (c := s0_728) lemma_3_4_i_qrh_holds hRS rfl s0_728_ok sig0_728_check rfl gm0_728_one_top
    gm0_728_one_primes gm0_728_lam_top gm0_728_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_144 : PieceQ :=
  { qp := s0_736.qp, S := s0_736.S, wl := 34625499151251355989, wh := 34625499151259744774, wbl := 0, wbh := 4194306,
    b := 8137054677951175513174179840, b' := 10578171081336528716882247680, rJa := 116298135780363568, rJb := 23, rb := 3, r2 := 4643999908365879338,
    k := 4127995, cn := 36893488147419103232, lamn := 250730499481847510073344,
    lg1 := gm0_736_one.lgs.getD 0 0, lgm1 := gm0_736_one.lgs.getD 1 0,
    lgl := gm0_736_lam.lgs.getD 0 0, lgml := gm0_736_lam.lgs.getD 1 0, sg := sig0_736.ts.sum,
    Sm := 3201604962896470236, lE := (7336873455372515143800422329 : ℤ), i := 4127995, lV := (341146928910921627899 : ℤ), ly := (516709131120315758859 : ℤ), ln2 := (293791143421136936317 : ℤ),
    li := (293791138952477617003 : ℤ), la := (287296164996676755729 : ℤ), llh := (175562202209444462609 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_144_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_144.pr.N pq9_144.pr.δ θ ≤ fx P pq9_144.S :=
  PieceQ.S_of hRS rfl rfl s0_736_ok
theorem pq9_144_K (hRS : Inputs.PsiBoundRS62) : pq9_144.ModelOK :=
  PieceQ.modelOK_of (c := s0_736) lemma_3_4_i_qrh_holds hRS rfl s0_736_ok sig0_736_check rfl gm0_736_one_top
    gm0_736_one_primes gm0_736_lam_top gm0_736_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_145 : PieceQ :=
  { qp := s0_744.qp, S := s0_744.S, wl := 34442262104888478784, wh := 34442262104896867561, wbl := 0, wbh := 4194306,
    b := 10578171081336528716882247680, b' := 13220598948298523127635247104, rJa := 113538155968471011, rJb := 23, rb := 3, r2 := 4643999908365879338,
    k := 5244616, cn := 36893488147419103232, lamn := 206969570670683264909312,
    lg1 := gm0_744_one.lgs.getD 0 0, lgm1 := gm0_744_one.lgs.getD 1 0,
    lgl := gm0_744_lam.lgs.getD 0 0, lgml := gm0_744_lam.lgs.getD 1 0, sg := sig0_744.ts.sum,
    Sm := 3199872711320427163, lE := (9360332930785209079356491279 : ℤ), i := 5244616, lV := (345286713761062798841 : ℤ), ly := (517310703650826535554 : ℤ), ln2 := (298207481335697667569 : ℤ),
    li := (298207477818458972694 : ℤ), la := (291735671405582651338 : ℤ), llh := (172023989889814068363 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_145_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_145.pr.N pq9_145.pr.δ θ ≤ fx P pq9_145.S :=
  PieceQ.S_of hRS rfl rfl s0_744_ok
theorem pq9_145_K (hRS : Inputs.PsiBoundRS62) : pq9_145.ModelOK :=
  PieceQ.modelOK_of (c := s0_744) lemma_3_4_i_qrh_holds hRS rfl s0_744_ok sig0_744_check rfl gm0_744_one_top
    gm0_744_one_primes gm0_744_lam_top gm0_744_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_146 : PieceQ :=
  { qp := s0_752.qp, S := s0_752.S, wl := 34261152996133180183, wh := 34261152996141568965, wbl := 0, wbh := 4194306,
    b := 13220598948298523127635247104, b' := 13751622405737487331946921984, rJa := 110870781042650885, rJb := 22, rb := 3, r2 := 4643999908365879338,
    k := 6823136, cn := 36893488147419103232, lamn := 172485450634029835485184,
    lg1 := gm0_752_one.lgs.getD 0 0, lgm1 := gm0_752_one.lgs.getD 1 0,
    lgl := gm0_752_lam.lgs.getD 0 0, lgml := gm0_752_lam.lgs.getD 1 0, sg := sig0_752.ts.sum,
    Sm := 3198184719336330216, lE := (12158017916819490419574603788 : ℤ), i := 6823136, lV := (349431317792651388350 : ℤ), ly := (518093224544596730835 : ℤ), ln2 := (303061135500883472654 : ℤ),
    li := (303061132797359202366 : ℤ), la := (296611931068223187453 : ℤ), llh := (168661906751995674134 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_146_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_146.pr.N pq9_146.pr.δ θ ≤ fx P pq9_146.S :=
  PieceQ.S_of hRS rfl rfl s0_752_ok
theorem pq9_146_K (hRS : Inputs.PsiBoundRS62) : pq9_146.ModelOK :=
  PieceQ.modelOK_of (c := s0_752) lemma_3_4_i_qrh_holds hRS rfl s0_752_ok sig0_752_check rfl gm0_752_one_top
    gm0_752_one_primes gm0_752_lam_top gm0_752_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_147 : PieceQ :=
  { qp := s0_752.qp, S := s0_752.S, wl := 34261152996133180183, wh := 34261152996141568965, wbl := 0, wbh := 4194306,
    b := 13751622405737487331946921984, b' := 17877109127458733311628673024, rJa := 110870781042650885, rJb := 22, rb := 3, r2 := 4643999908365879338,
    k := 6823136, cn := 36893488147419103232, lamn := 172485450634029835485184,
    lg1 := gm0_752_one.lgs.getD 0 0, lgm1 := gm0_752_one.lgs.getD 1 0,
    lgl := gm0_752_lam.lgs.getD 0 0, lgml := gm0_752_lam.lgs.getD 1 0, sg := sig0_752.ts.sum,
    Sm := 3198184719336330216, lE := (12158017916819490419574603788 : ℤ), i := 6823136, lV := (349431317792651388350 : ℤ), ly := (518093224544596730835 : ℤ), ln2 := (303061135500883472654 : ℤ),
    li := (303061132797359202366 : ℤ), la := (296611931068223187453 : ℤ), llh := (168661906751995674134 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_147_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_147.pr.N pq9_147.pr.δ θ ≤ fx P pq9_147.S :=
  PieceQ.S_of hRS rfl rfl s0_752_ok
theorem pq9_147_K (hRS : Inputs.PsiBoundRS62) : pq9_147.ModelOK :=
  PieceQ.modelOK_of (c := s0_752) lemma_3_4_i_qrh_holds hRS rfl s0_752_ok sig0_752_check rfl gm0_752_one_top
    gm0_752_one_primes gm0_752_lam_top gm0_752_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_148 : PieceQ :=
  { qp := s0_760.qp, S := s0_760.S, wl := 34082126682242559765, wh := 34082126682250948539, wbl := 0, wbh := 4194306,
    b := 17877109127458733311628673024, b' := 22779383925289639397069684736, rJa := 108291988110480544, rJb := 22, rb := 3, r2 := 4643999908365879338,
    k := 7880721, cn := 36893488147419103232, lamn := 344646328053617840357376,
    lg1 := gm0_760_one.lgs.getD 0 0, lgm1 := gm0_760_one.lgs.getD 1 0,
    lgl := gm0_760_lam.lgs.getD 0 0, lgml := gm0_760_lam.lgs.getD 1 0, sg := sig0_760.ts.sum,
    Sm := 3196539358209265148, lE := (14445581897085773379169306761 : ℤ), i := 7880721, lV := (353580637932382826791 : ℤ), ly := (535011489147757179905 : ℤ), ln2 := (305719314776283624144 : ℤ),
    li := (305719312435574129389 : ℤ), la := (299292171406578969863 : ℤ), llh := (181430851215424684763 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_148_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_148.pr.N pq9_148.pr.δ θ ≤ fx P pq9_148.S :=
  PieceQ.S_of hRS rfl rfl s0_760_ok
theorem pq9_148_K (hRS : Inputs.PsiBoundRS62) : pq9_148.ModelOK :=
  PieceQ.modelOK_of (c := s0_760) lemma_3_4_i_qrh_holds hRS rfl s0_760_ok sig0_760_check rfl gm0_760_one_top
    gm0_760_one_primes gm0_760_lam_top gm0_760_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_149 : PieceQ :=
  { qp := s0_760.qp, S := s0_760.S, wl := 34082126682242559765, wh := 34082126682250948539, wbl := 0, wbh := 4194306,
    b := 22779383925289639397069684736, b' := 26441197896597046255270494208, rJa := 108291988110480544, rJb := 22, rb := 3, r2 := 4643999908365879338,
    k := 7880721, cn := 36893488147419103232, lamn := 344646328053617840357376,
    lg1 := gm0_760_one.lgs.getD 0 0, lgm1 := gm0_760_one.lgs.getD 1 0,
    lgl := gm0_760_lam.lgs.getD 0 0, lgml := gm0_760_lam.lgs.getD 1 0, sg := sig0_760.ts.sum,
    Sm := 3196539358209265148, lE := (14445581897085773379169306761 : ℤ), i := 7880721, lV := (353580637932382826791 : ℤ), ly := (535011489147757179905 : ℤ), ln2 := (305719314776283624144 : ℤ),
    li := (305719312435574129389 : ℤ), la := (299292171406578969863 : ℤ), llh := (181430851215424684763 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_149_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_149.pr.N pq9_149.pr.δ θ ≤ fx P pq9_149.S :=
  PieceQ.S_of hRS rfl rfl s0_760_ok
theorem pq9_149_K (hRS : Inputs.PsiBoundRS62) : pq9_149.ModelOK :=
  PieceQ.modelOK_of (c := s0_760) lemma_3_4_i_qrh_holds hRS rfl s0_760_ok sig0_760_check rfl gm0_760_one_top
    gm0_760_one_primes gm0_760_lam_top gm0_760_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def pq9_150 : PieceQ :=
  { qp := s0_760.qp, S := s0_760.S, wl := 34082126682242559765, wh := 34082126682250948539, wbl := 0, wbh := 4194306,
    b := 26441197896597046255270494208, b' := 0, rJa := 108291988110480544, rJb := 22, rb := 3, r2 := 4643999908365879338,
    k := 7880721, cn := 36893488147419103232, lamn := 344646328053617840357376,
    lg1 := gm0_760_one.lgs.getD 0 0, lgm1 := gm0_760_one.lgs.getD 1 0,
    lgl := gm0_760_lam.lgs.getD 0 0, lgml := gm0_760_lam.lgs.getD 1 0, sg := sig0_760.ts.sum,
    Sm := 3196539358209265148, lE := (14445581897085773379169306761 : ℤ), i := 7880721, lV := (353580637932382826791 : ℤ), ly := (535011489147757179905 : ℤ), ln2 := (305719314776283624144 : ℤ),
    li := (305719312435574129389 : ℤ), la := (299292171406578969863 : ℤ), llh := (181430851215424684763 : ℤ), lN := (0 : ℤ), lD := (0 : ℤ) }
theorem pq9_150_S (hRS : Inputs.PsiBoundRS62) :
    ∀ θ, modelXQ pq9_150.pr.N pq9_150.pr.δ θ ≤ fx P pq9_150.S :=
  PieceQ.S_of hRS rfl rfl s0_760_ok
theorem pq9_150_K (hRS : Inputs.PsiBoundRS62) : pq9_150.ModelOK :=
  PieceQ.modelOK_of (c := s0_760) lemma_3_4_i_qrh_holds hRS rfl s0_760_ok sig0_760_check rfl gm0_760_one_top
    gm0_760_one_primes gm0_760_lam_top gm0_760_lam_primes (t := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩

def setQ9 : PSetQ :=
  { dn := 16652448597170028,
    ps := [pq9_0, pq9_1, pq9_2, pq9_3, pq9_4, pq9_5, pq9_6, pq9_7,
      pq9_8, pq9_9, pq9_10, pq9_11, pq9_12, pq9_13, pq9_14, pq9_15,
      pq9_16, pq9_17, pq9_18, pq9_19, pq9_20, pq9_21, pq9_22, pq9_23,
      pq9_24, pq9_25, pq9_26, pq9_27, pq9_28, pq9_29, pq9_30, pq9_31,
      pq9_32, pq9_33, pq9_34, pq9_35, pq9_36, pq9_37, pq9_38, pq9_39,
      pq9_40, pq9_41, pq9_42, pq9_43, pq9_44, pq9_45, pq9_46, pq9_47,
      pq9_48, pq9_49, pq9_50, pq9_51, pq9_52, pq9_53, pq9_54, pq9_55,
      pq9_56, pq9_57, pq9_58, pq9_59, pq9_60, pq9_61, pq9_62, pq9_63,
      pq9_64, pq9_65, pq9_66, pq9_67, pq9_68, pq9_69, pq9_70, pq9_71,
      pq9_72, pq9_73, pq9_74, pq9_75, pq9_76, pq9_77, pq9_78, pq9_79,
      pq9_80, pq9_81, pq9_82, pq9_83, pq9_84, pq9_85, pq9_86, pq9_87,
      pq9_88, pq9_89, pq9_90, pq9_91, pq9_92, pq9_93, pq9_94, pq9_95,
      pq9_96, pq9_97, pq9_98, pq9_99, pq9_100, pq9_101, pq9_102, pq9_103,
      pq9_104, pq9_105, pq9_106, pq9_107, pq9_108, pq9_109, pq9_110, pq9_111,
      pq9_112, pq9_113, pq9_114, pq9_115, pq9_116, pq9_117, pq9_118, pq9_119,
      pq9_120, pq9_121, pq9_122, pq9_123, pq9_124, pq9_125, pq9_126, pq9_127,
      pq9_128, pq9_129, pq9_130, pq9_131, pq9_132, pq9_133, pq9_134, pq9_135,
      pq9_136, pq9_137, pq9_138, pq9_139, pq9_140, pq9_141, pq9_142, pq9_143,
      pq9_144, pq9_145, pq9_146, pq9_147, pq9_148, pq9_149, pq9_150],
    rr := 156705012699613150694, la := (52188458594618693678 : ℤ) }

theorem setQ9_ok : setQ9.ok = true := by decide +kernel

theorem setQ9_S (hRS : Inputs.PsiBoundRS62) :
    ∀ pc ∈ setQ9.ps, ∀ θ, modelXQ pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by
  intro pc hpc
  simp only [setQ9, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pq9_0_S hRS
  · exact pq9_1_S hRS
  · exact pq9_2_S hRS
  · exact pq9_3_S hRS
  · exact pq9_4_S hRS
  · exact pq9_5_S hRS
  · exact pq9_6_S hRS
  · exact pq9_7_S hRS
  · exact pq9_8_S hRS
  · exact pq9_9_S hRS
  · exact pq9_10_S hRS
  · exact pq9_11_S hRS
  · exact pq9_12_S hRS
  · exact pq9_13_S hRS
  · exact pq9_14_S hRS
  · exact pq9_15_S hRS
  · exact pq9_16_S hRS
  · exact pq9_17_S hRS
  · exact pq9_18_S hRS
  · exact pq9_19_S hRS
  · exact pq9_20_S hRS
  · exact pq9_21_S hRS
  · exact pq9_22_S hRS
  · exact pq9_23_S hRS
  · exact pq9_24_S hRS
  · exact pq9_25_S hRS
  · exact pq9_26_S hRS
  · exact pq9_27_S hRS
  · exact pq9_28_S hRS
  · exact pq9_29_S hRS
  · exact pq9_30_S hRS
  · exact pq9_31_S hRS
  · exact pq9_32_S hRS
  · exact pq9_33_S hRS
  · exact pq9_34_S hRS
  · exact pq9_35_S hRS
  · exact pq9_36_S hRS
  · exact pq9_37_S hRS
  · exact pq9_38_S hRS
  · exact pq9_39_S hRS
  · exact pq9_40_S hRS
  · exact pq9_41_S hRS
  · exact pq9_42_S hRS
  · exact pq9_43_S hRS
  · exact pq9_44_S hRS
  · exact pq9_45_S hRS
  · exact pq9_46_S hRS
  · exact pq9_47_S hRS
  · exact pq9_48_S hRS
  · exact pq9_49_S hRS
  · exact pq9_50_S hRS
  · exact pq9_51_S hRS
  · exact pq9_52_S hRS
  · exact pq9_53_S hRS
  · exact pq9_54_S hRS
  · exact pq9_55_S hRS
  · exact pq9_56_S hRS
  · exact pq9_57_S hRS
  · exact pq9_58_S hRS
  · exact pq9_59_S hRS
  · exact pq9_60_S hRS
  · exact pq9_61_S hRS
  · exact pq9_62_S hRS
  · exact pq9_63_S hRS
  · exact pq9_64_S hRS
  · exact pq9_65_S hRS
  · exact pq9_66_S hRS
  · exact pq9_67_S hRS
  · exact pq9_68_S hRS
  · exact pq9_69_S hRS
  · exact pq9_70_S hRS
  · exact pq9_71_S hRS
  · exact pq9_72_S hRS
  · exact pq9_73_S hRS
  · exact pq9_74_S hRS
  · exact pq9_75_S hRS
  · exact pq9_76_S hRS
  · exact pq9_77_S hRS
  · exact pq9_78_S hRS
  · exact pq9_79_S hRS
  · exact pq9_80_S hRS
  · exact pq9_81_S hRS
  · exact pq9_82_S hRS
  · exact pq9_83_S hRS
  · exact pq9_84_S hRS
  · exact pq9_85_S hRS
  · exact pq9_86_S hRS
  · exact pq9_87_S hRS
  · exact pq9_88_S hRS
  · exact pq9_89_S hRS
  · exact pq9_90_S hRS
  · exact pq9_91_S hRS
  · exact pq9_92_S hRS
  · exact pq9_93_S hRS
  · exact pq9_94_S hRS
  · exact pq9_95_S hRS
  · exact pq9_96_S hRS
  · exact pq9_97_S hRS
  · exact pq9_98_S hRS
  · exact pq9_99_S hRS
  · exact pq9_100_S hRS
  · exact pq9_101_S hRS
  · exact pq9_102_S hRS
  · exact pq9_103_S hRS
  · exact pq9_104_S hRS
  · exact pq9_105_S hRS
  · exact pq9_106_S hRS
  · exact pq9_107_S hRS
  · exact pq9_108_S hRS
  · exact pq9_109_S hRS
  · exact pq9_110_S hRS
  · exact pq9_111_S hRS
  · exact pq9_112_S hRS
  · exact pq9_113_S hRS
  · exact pq9_114_S hRS
  · exact pq9_115_S hRS
  · exact pq9_116_S hRS
  · exact pq9_117_S hRS
  · exact pq9_118_S hRS
  · exact pq9_119_S hRS
  · exact pq9_120_S hRS
  · exact pq9_121_S hRS
  · exact pq9_122_S hRS
  · exact pq9_123_S hRS
  · exact pq9_124_S hRS
  · exact pq9_125_S hRS
  · exact pq9_126_S hRS
  · exact pq9_127_S hRS
  · exact pq9_128_S hRS
  · exact pq9_129_S hRS
  · exact pq9_130_S hRS
  · exact pq9_131_S hRS
  · exact pq9_132_S hRS
  · exact pq9_133_S hRS
  · exact pq9_134_S hRS
  · exact pq9_135_S hRS
  · exact pq9_136_S hRS
  · exact pq9_137_S hRS
  · exact pq9_138_S hRS
  · exact pq9_139_S hRS
  · exact pq9_140_S hRS
  · exact pq9_141_S hRS
  · exact pq9_142_S hRS
  · exact pq9_143_S hRS
  · exact pq9_144_S hRS
  · exact pq9_145_S hRS
  · exact pq9_146_S hRS
  · exact pq9_147_S hRS
  · exact pq9_148_S hRS
  · exact pq9_149_S hRS
  · exact pq9_150_S hRS

theorem setQ9_K (hRS : Inputs.PsiBoundRS62) : ∀ pc ∈ setQ9.ps, pc.ModelOK := by
  intro pc hpc
  simp only [setQ9, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pq9_0_K
  · exact pq9_1_K
  · exact pq9_2_K
  · exact pq9_3_K
  · exact pq9_4_K
  · exact pq9_5_K
  · exact pq9_6_K
  · exact pq9_7_K
  · exact pq9_8_K hRS
  · exact pq9_9_K hRS
  · exact pq9_10_K hRS
  · exact pq9_11_K hRS
  · exact pq9_12_K hRS
  · exact pq9_13_K hRS
  · exact pq9_14_K hRS
  · exact pq9_15_K hRS
  · exact pq9_16_K hRS
  · exact pq9_17_K hRS
  · exact pq9_18_K hRS
  · exact pq9_19_K hRS
  · exact pq9_20_K hRS
  · exact pq9_21_K hRS
  · exact pq9_22_K hRS
  · exact pq9_23_K hRS
  · exact pq9_24_K hRS
  · exact pq9_25_K hRS
  · exact pq9_26_K hRS
  · exact pq9_27_K hRS
  · exact pq9_28_K hRS
  · exact pq9_29_K hRS
  · exact pq9_30_K hRS
  · exact pq9_31_K hRS
  · exact pq9_32_K hRS
  · exact pq9_33_K hRS
  · exact pq9_34_K hRS
  · exact pq9_35_K hRS
  · exact pq9_36_K hRS
  · exact pq9_37_K hRS
  · exact pq9_38_K hRS
  · exact pq9_39_K hRS
  · exact pq9_40_K hRS
  · exact pq9_41_K hRS
  · exact pq9_42_K hRS
  · exact pq9_43_K hRS
  · exact pq9_44_K hRS
  · exact pq9_45_K hRS
  · exact pq9_46_K hRS
  · exact pq9_47_K hRS
  · exact pq9_48_K hRS
  · exact pq9_49_K hRS
  · exact pq9_50_K hRS
  · exact pq9_51_K hRS
  · exact pq9_52_K hRS
  · exact pq9_53_K hRS
  · exact pq9_54_K hRS
  · exact pq9_55_K hRS
  · exact pq9_56_K hRS
  · exact pq9_57_K hRS
  · exact pq9_58_K hRS
  · exact pq9_59_K hRS
  · exact pq9_60_K hRS
  · exact pq9_61_K hRS
  · exact pq9_62_K hRS
  · exact pq9_63_K hRS
  · exact pq9_64_K hRS
  · exact pq9_65_K hRS
  · exact pq9_66_K hRS
  · exact pq9_67_K hRS
  · exact pq9_68_K hRS
  · exact pq9_69_K hRS
  · exact pq9_70_K hRS
  · exact pq9_71_K hRS
  · exact pq9_72_K hRS
  · exact pq9_73_K hRS
  · exact pq9_74_K hRS
  · exact pq9_75_K hRS
  · exact pq9_76_K hRS
  · exact pq9_77_K hRS
  · exact pq9_78_K hRS
  · exact pq9_79_K hRS
  · exact pq9_80_K hRS
  · exact pq9_81_K hRS
  · exact pq9_82_K hRS
  · exact pq9_83_K hRS
  · exact pq9_84_K hRS
  · exact pq9_85_K hRS
  · exact pq9_86_K hRS
  · exact pq9_87_K hRS
  · exact pq9_88_K hRS
  · exact pq9_89_K hRS
  · exact pq9_90_K hRS
  · exact pq9_91_K hRS
  · exact pq9_92_K hRS
  · exact pq9_93_K hRS
  · exact pq9_94_K hRS
  · exact pq9_95_K hRS
  · exact pq9_96_K hRS
  · exact pq9_97_K hRS
  · exact pq9_98_K hRS
  · exact pq9_99_K hRS
  · exact pq9_100_K hRS
  · exact pq9_101_K hRS
  · exact pq9_102_K hRS
  · exact pq9_103_K hRS
  · exact pq9_104_K hRS
  · exact pq9_105_K hRS
  · exact pq9_106_K hRS
  · exact pq9_107_K hRS
  · exact pq9_108_K hRS
  · exact pq9_109_K hRS
  · exact pq9_110_K hRS
  · exact pq9_111_K hRS
  · exact pq9_112_K hRS
  · exact pq9_113_K hRS
  · exact pq9_114_K hRS
  · exact pq9_115_K hRS
  · exact pq9_116_K hRS
  · exact pq9_117_K hRS
  · exact pq9_118_K hRS
  · exact pq9_119_K hRS
  · exact pq9_120_K hRS
  · exact pq9_121_K hRS
  · exact pq9_122_K hRS
  · exact pq9_123_K hRS
  · exact pq9_124_K hRS
  · exact pq9_125_K hRS
  · exact pq9_126_K hRS
  · exact pq9_127_K hRS
  · exact pq9_128_K hRS
  · exact pq9_129_K hRS
  · exact pq9_130_K hRS
  · exact pq9_131_K hRS
  · exact pq9_132_K hRS
  · exact pq9_133_K hRS
  · exact pq9_134_K hRS
  · exact pq9_135_K hRS
  · exact pq9_136_K hRS
  · exact pq9_137_K hRS
  · exact pq9_138_K hRS
  · exact pq9_139_K hRS
  · exact pq9_140_K hRS
  · exact pq9_141_K hRS
  · exact pq9_142_K hRS
  · exact pq9_143_K hRS
  · exact pq9_144_K hRS
  · exact pq9_145_K hRS
  · exact pq9_146_K hRS
  · exact pq9_147_K hRS
  · exact pq9_148_K hRS
  · exact pq9_149_K hRS
  · exact pq9_150_K hRS

def ivsQ9 : List IvQ := [
  ⟨42475197918399865001345024, 64222499252620593614290944, 132870061732945402527744, 0, 102, 270236370577058689252, 922337203685477580⟩,
  ⟨64222499252620593614290944, 97104418869962342836207616, 195792825968989233479680, 0, 105, 277862868443403238388, 922337203685477580⟩,
  ⟨97104418869962342836207616, 146821881331383064292491264, 290611851191220990640128, 0, 107, 285489366309747789180, 922337203685477580⟩,
  ⟨146821881331383064292491264, 221994684573051194034880512, 426684716526159924297728, 0, 110, 293115864176092339209, 922337203685477580⟩,
  ⟨221994684573051194034880512, 335655963074453391361966080, 634387718065829481283584, 0, 113, 300742362042436889065, 922337203685477580⟩,
  ⟨335655963074453391361966080, 507511816168573503000281088, 938760573718771510804480, 0, 116, 308368859908781438082, 922337203685477580⟩,
  ⟨507511816168573503000281088, 767357866046883171171041280, 779794129402838453846016, 0, 119, 315995357775125986970, 922337203685477580⟩,
  ⟨767357866046883171171041280, 1160245093462887371303288832, 2071449944479211735482368, 0, 121, 323621855641470537590, 922337203685477580⟩,
  ⟨1160245093462887371303288832, 1754290581315885832953921536, 3058732402520426742284288, 0, 125, 331248353507815087639, 922337203685477580⟩,
  ⟨1754290581315885832953921536, 2652487358949619234290794496, 4582806484417031931166720, 0, 126, 338874851374159638768, 922337203685477580⟩,
  ⟨2652487358949619234290794496, 4010560886731824115121913856, 6778588673112047110586368, 0, 129, 346501349240504187546, 922337203685477580⟩,
  ⟨4010560886731824115121913856, 6063968060738518642606473216, 10205662716383859348340736, 0, 130, 354127847106848736564, 922337203685477580⟩,
  ⟨6063968060738518642606473216, 9168719707836641515831033856, 15055199519083273232842752, 0, 133, 361754344973193288118, 922337203685477580⟩,
  ⟨9168719707836641515831033856, 13863104198249004751501918208, 21631461000500830223204352, 0, 136, 369380842839537840577, 922337203685477580⟩,
  ⟨13863104198249004751501918208, 20961013547752499476764295168, 33503673328148960847593472, 0, 137, 377007340705882394063, 922337203685477580⟩,
  ⟨20961013547752499476764295168, 31693052484201784029126590464, 49747358445289038669676544, 0, 140, 384633838572226947628, 922337203685477580⟩,
  ⟨31693052484201784029126590464, 39806473920157443836807741440, 62046220400541473794162688, 0, 141, 392260336438571500221, 922337203685477580⟩,
  ⟨39806473920157443836807741440, 49996931243717748755343081472, 77930048358260283631730688, 0, 141, 396464940964007542317, 922337203685477580⟩,
  ⟨49996931243717748755343081472, 62796145642109496799573049344, 96880430432465940081803264, 0, 143, 400669545489443582719, 922337203685477580⟩,
  ⟨62796145642109496799573049344, 78871958926489529669113610240, 120871281988738448403464192, 0, 144, 404874150014879624662, 922337203685477580⟩,
  ⟨78871958926489529669113610240, 99063180411670852079156461568, 150821881913962948777213952, 0, 145, 409078754540315665718, 922337203685477580⟩,
  ⟨99063180411670852079156461568, 124423354597058592181745352704, 188216782667812235364007936, 0, 147, 413283359065751706903, 922337203685477580⟩,
  ⟨124423354597058592181745352704, 156275733373905597691246673920, 234911226732617816764055552, 0, 148, 417487963591187747857, 922337203685477580⟩,
  ⟨156275733373905597691246673920, 184467440737095516160000000000, 277288557346808039814987776, 0, 149, 421692568116623789216, 922337203685477580⟩]

theorem ivsQ9_c0 : ((ivsQ9.drop 0).take 8).all (IvQ.check setQ9) = true := by decide +kernel

theorem ivsQ9_c1 : ((ivsQ9.drop 8).take 8).all (IvQ.check setQ9) = true := by decide +kernel

theorem ivsQ9_c2 : ((ivsQ9.drop 16).take 8).all (IvQ.check setQ9) = true := by decide +kernel

theorem ivsQ9_cEnd : (ivsQ9.drop 24).all (IvQ.check setQ9) = true := by decide +kernel

theorem ivsQ9_ok : ivsQ9.all (IvQ.check setQ9) = true := by
  have hs := (SBound.all_drop_step _ _ 0 8 ivsQ9_c0 (SBound.all_drop_step _ _ 8 8 ivsQ9_c1 (SBound.all_drop_step _ _ 16 8 ivsQ9_c2 ivsQ9_cEnd)))
  rwa [List.drop_zero] at hs

end MertensNote.GBoundQ.Data
