import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156
import Proofs.PolynomialRings.WittSubspaceNs82PolynomialRingsEqPart2
import Proofs.PolynomialRings.WittSubspaceNs82PolynomialRingsEq
import Proofs.PolynomialRings.WittSubspaceNs82PolySuppMem
import Proofs.PolynomialRings.WittSubspaceNs82PolyEqMvpoly
import Proofs.MatrixLinear.WittSubspaceNs82MatrixLinear898
import Proofs.PolynomialRings.WittSubspaceNs82PolynomialRingsEqPart5

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

theorem polynomial_rings_eq_lem_4654 : MvpolyPolyDerivStruct12 := by
  intro F _ _ q j G B hq hG hsq matrix_linear_le_lem_662 hB h_step_hyp_40776
  have h_eventually_hyp_76 : mvpolyPolyMvpolyDef_28 j G = wittSubspaceDef_454 (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, mvpoly_poly_coeff_eq_lem_106, -⟩ := polynomial_rings_eq_lem_5218 (𝓞 F) (j : 𝓞 F) G
  have h_sqrt_le_hyp_24 : Squarefree (map (algebraMap (𝓞 F) F) (mvpolyPolyMvpolyDef_28 j G)) := by
    rw [h_eventually_hyp_76, mvpoly_poly_coeff_eq_lem_106, map_natCast]
    exact polynomial_rings_eq_lem_4864 polynomial_rings_eq_lem_5218 F _ _ hsq
  exact polynomial_rings_eq_lem_2824 supp_mem_lem_28 polynomial_rings_eq_lem_6572 matrix_linear_eq_lem_4130 F q (mvpolyPolyMvpolyDef_28 j G) B hq (hhom q hG) h_sqrt_le_hyp_24 matrix_linear_le_lem_662 hB h_step_hyp_40776

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
