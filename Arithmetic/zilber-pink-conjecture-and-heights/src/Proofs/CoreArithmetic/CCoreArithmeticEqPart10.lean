import Mathlib
import Proofs.ArtinGalois.CArtinGalois248
import Proofs.PolynomialRings.CPolynomialRingsNe
import Proofs.PolynomialRings.PolynomialRingsNs1476LogSqrtSum
import Proofs.ArtinGalois.CArtinGaloisEqPart6
import Proofs.AbelianHeights.AbelianHeightsNs60AbelianHeightsEq
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

theorem core_arithmetic_eq_lem_9684 (h_step_hyp_24008 : MvpolyPolyIdealStruct166) (hL : IsNatDegExistsPred24) : IsPolynomialRingsLePred174 :=
  artin_galois_prop_lem_1918 polynomial_rings_eq_lem_3572 polynomial_rings_eq_lem_4868 PolynomialRingsNs360.G.card_eq_lem_362 PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 h_step_hyp_24008 hL artin_galois_eq_lem_2550

theorem core_arithmetic_eq_lem_7510 (h_step_hyp_24008 : MvpolyPolyIdealStruct166) (hL : IsNatDegExistsPred24) : IsArtinGaloisEqPred1824 :=
  polynomial_rings_eq_lem_3128 (core_arithmetic_eq_lem_9684 h_step_hyp_24008 hL)

theorem core_arithmetic_eq_lem_17356 (h_step_hyp_24008 : MvpolyPolyIdealStruct166) (hL : IsNatDegExistsPred24) : PolynomialRingsNs360.ZilberPinkHolds :=
  core_arithmetic_eq_lem_7510 h_step_hyp_24008 hL

end PolynomialRingsNs360.C
