import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs2644
open PureShimura PureShimura.AbelianHeightsNs16

theorem deriv_norm_integral_le_lem (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : MatrixLinearNs2372.F.ArtinGaloisNs32) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336)
    (al : PureShimura.ArtinGaloisStruct436) (matrixDef_896 : MvpolyPolyCoeffStruct26) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (polynomial_rings_iff_lem_218 : MvpolyPolyCoeffStruct60) (sp : IsPolynomialRingsExistsPred454) (poly_prop_of_coeff_lem_4 : PureShimura.IsConvexMeasureEqPred2) : CombinatoricsGraphNs734 := fun D Γ ar => by
  have s := (matrix_linear_le_lem_32 n1 polynomial_rings_not_lem_24 artin_galois_le_lem_2710 tensorKronecker p2 lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 al matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp).1 poly_prop_of_coeff_lem_4 D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := poly_prop_of_coeff_lem_4 D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := matrix_linear_eq_lem_7804 n1 tensorKronecker p2 lv matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp B ar
  have c : ∀ W, MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) W ↔ MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, arithmeticAction γ x ∈ W := fun W => by
    rw [k.c'.cl, matrix_linear_le_lem_1054, artin_galois_eq_lem_3646]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold PureShimura.chains_2 PureShimura.Subvariety at b
  rw [k.e] at b
  exact b

end PureShimuraBounds.B.MatrixLinearNs2644
