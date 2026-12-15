import Proofs.CoreArithmetic.CoreArithmeticNs2720SchemesCurvesNs36
import Proofs.CoreArithmetic.NSubmoduleMem6
import Proofs.CoreArithmetic.CoreArithmeticNs116CoreArithmetic3652
import Proofs.CoreArithmetic.CoreArithmeticNs1418AbsExists
import Proofs.CoreArithmetic.CoreArithmeticEqPart35
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1854FinrankExists56
import Proofs.CoreArithmetic.ComplexAnalyticNs108CoreArithmetic1506
import Proofs.CoreArithmetic.PNatDegExists
import Proofs.MatrixLinear.MNormLePred22

set_option autoImplicit false
namespace CoreArithmeticNs1418.J
open MatrixLinearNs2372 CoreArithmeticNs2720

theorem core_arithmetic_eq_lem_22106 : MatrixLinearNs1854.Frame :=
  ⟨core_arithmetic_eq_lem_24544 ⟨⟩, core_arithmetic_eq_lem_3062 ⟨⟩, core_arithmetic_eq_lem_4294 ⟨⟩, core_arithmetic_eq_lem_22408 ⟨⟩, core_arithmetic_eq_lem_22260 ⟨⟩, core_arithmetic_eq_lem_14468 ⟨⟩, core_arithmetic_eq_lem_24438 ⟨⟩, core_arithmetic_eq_lem_4204 ⟨⟩, core_arithmetic_eq_lem_21636 ⟨⟩, core_arithmetic_eq_lem_17414 ⟨⟩,
    core_arithmetic_eq_lem_7694 ⟨⟩, core_arithmetic_eq_lem_9818 ⟨⟩, core_arithmetic_eq_lem_3984 ⟨⟩, core_arithmetic_eq_lem_23262 ⟨⟩, core_arithmetic_eq_lem_20924 ⟨⟩, core_arithmetic_eq_lem_4390 ⟨⟩, core_arithmetic_eq_lem_5034 ⟨⟩, core_arithmetic_eq_lem_4738 ⟨⟩, core_arithmetic_eq_lem_3232 ⟨⟩,
    core_arithmetic_eq_lem_9722 ⟨⟩, core_arithmetic_eq_lem_11316 ⟨⟩, core_arithmetic_eq_lem_19080 ⟨⟩, core_arithmetic_eq_lem_12162 ⟨⟩, core_arithmetic_eq_lem_13520 ⟨⟩⟩

theorem core_arithmetic_eq_lem_780 : ArtinGaloisNs1714.IsCardLePred72 :=
  have h := MatrixLinearNs2726.CoreArithmeticNs116.core_arithmetic_prop_lem_3652
  have l := ArtinGaloisNs1714.CoreArithmeticNs116.core_arithmetic_prop_lem_3652
  l.card_le_of_mvpoly_poly_lem_20 h.alg (l.IsAbelianHeightsLePred24 h.alg h.reg) (l.low h.alg
    (h.hyp h.alg (h.artin_galois_exists_lem_670 h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (l.fork l.rel l.lift))

end CoreArithmeticNs1418.J
