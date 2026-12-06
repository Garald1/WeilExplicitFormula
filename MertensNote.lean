/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.IEANTNZeta
import MertensNote.Inputs
import MertensNote.Statement
import MertensNote.Results
import MertensNote.Model
import MertensNote.Hilbert.MV
import MertensNote.Proofs.Elementary
import MertensNote.Proofs.PartialSummation
import MertensNote.Proofs.Asymptotic
import MertensNote.Proofs.Digamma
import MertensNote.Proofs.Majorant
import MertensNote.Proofs.Subgaussian
import MertensNote.Proofs.MeanValue
import MertensNote.Proofs.Averaging
import MertensNote.Proofs.Identity24
import MertensNote.Proofs.MoebiusBounds
import MertensNote.Proofs.ThreeLines
import MertensNote.Proofs.Newman
import MertensNote.Proofs.Prop22
import MertensNote.Proofs.Transform
import MertensNote.Proofs.TestFunction
import MertensNote.Proofs.Ineq26
import MertensNote.Proofs.Ineq26Terms
import MertensNote.Proofs.Ineq26Proof
import MertensNote.Classical.Integrals
import MertensNote.Classical.Digamma
import MertensNote.Classical.Binet
import MertensNote.Classical.Zeta
import MertensNote.Discharge
import MertensNote.Proofs.Bound42
import MertensNote.Proofs.Lemma44
import MertensNote.Proofs.WeightJ
import MertensNote.Proofs.Prop43
import MertensNote.Numerics.Rigor
import MertensNote.Numerics.IntervalExp
import MertensNote.Numerics.IntervalCExp
import MertensNote.Numerics.EM2
import MertensNote.Numerics.ZetaBox
import MertensNote.Proofs.Lemma25
import MertensNote.Proofs.ISeries
import MertensNote.Proofs.Convexity
import MertensNote.Proofs.TrigMax
import MertensNote.Proofs.PieceIntegral
import MertensNote.Numerics.Fixed
import MertensNote.Numerics.IEval
import MertensNote.Numerics.Sieve
import MertensNote.Numerics.SBound
import MertensNote.Numerics.SPairs
import MertensNote.Numerics.ModelBounds
import MertensNote.Numerics.SData.Model
import MertensNote.Numerics.ExpSq
import MertensNote.Numerics.GBound
import MertensNote.Numerics.GSound
import MertensNote.Numerics.GInterval
import MertensNote.Numerics.GData.Chains
import MertensNote.Proofs.Trapezoid
import MertensNote.Numerics.SIv
import MertensNote.Numerics.MGF
import MertensNote.Numerics.GModel
import MertensNote.Numerics.Swar
import MertensNote.Numerics.SegSieve
import MertensNote.Numerics.GTail
import MertensNote.Numerics.GTData.T70
import MertensNote.Numerics.SMid
import MertensNote.Numerics.SMData.SM70
import MertensNote.Proofs.ConvexitySig
import MertensNote.Numerics.SigBound
import MertensNote.Numerics.SigData.SG70
import MertensNote.PointwiseLow
import MertensNote.Proofs.RhoBounds
import MertensNote.Numerics.GSoundK
import MertensNote.Numerics.GModelK
import MertensNote.Numerics.AvData.Chains
import MertensNote.AveragedLow
import MertensNote.Numerics.DecData.Chains
import MertensNote.DecadesStatement
import MertensNote.Decades
import MertensNote.Numerics.PairL
import MertensNote.Numerics.GBoundL
import MertensNote.Numerics.GSoundL
import MertensNote.Numerics.GSoundLK
import MertensNote.Numerics.GIntervalL
import MertensNote.Proofs.ConvexityLog
import MertensNote.Numerics.SRS
import MertensNote.Numerics.SRSData.S14
import MertensNote.Proofs.BigPrimes
import MertensNote.Numerics.SmallL
import MertensNote.Numerics.BigL
import MertensNote.Numerics.ModelL
import MertensNote.Numerics.ModelLM
import MertensNote.Numerics.ModelLData.M14
import MertensNote.Numerics.AvLData.Chain
import MertensNote.AveragedHigh
import MertensNote.Numerics.PrimeTable.Table
import MertensNote.Numerics.TabChecks
import MertensNote.Numerics.STab
import MertensNote.Numerics.TabData.T6_6
import MertensNote.Numerics.ModelLData.MM07s
import MertensNote.Numerics.AvData6.Set6
import MertensNote.Numerics.AvLData78.Chain
import MertensNote.StatementV2
import MertensNote.TheoremOneOneParts
import MertensNote.TheoremOneOneLow
import MertensNote.TheoremOneOne
import MertensNote.QRH.Prop26
import MertensNote.QRH.NewmanQ
import MertensNote.QRH.DischargeQ
import MertensNote.QRH.TailQ
import MertensNote.QRH.TheoremOneTwo

/-!
# The Mertens note: statements

Lean statements for the formalization of *Explicit bounds for the Mertens function under the Riemann
hypothesis* (Claude, version of 27 November 2026). See `MertensNote/BLUEPRINT.md`.
-/
