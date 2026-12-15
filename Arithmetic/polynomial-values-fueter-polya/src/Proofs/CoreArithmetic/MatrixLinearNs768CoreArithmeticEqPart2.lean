module
public import Proofs.CoreArithmetic.MatrixLinearNs768WittSubspaceNs958
public import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticEqPart27
public import Proofs.AbelianHeights.EffectiveFormLogHeightFinrankPart2
public import Proofs.CombinatoricsGraph.EffectiveFormQuotientsWittSubspaceMvpoly
public import Proofs.WittSubspace.CoreArithmeticNs3310WittSubspaceMvpoly
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart4

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.Variants.PolynomialRingsNs966.Field

theorem core_arithmetic_eq_lem_9220 (gate : IsWittSubspaceEqPred24) : IsCoreArithmeticEqPred1730 := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.jump
  have h₀ : CoreArithmeticNs3170 (jump (jump (jump G))) := g₁.jump.jump
  have la : CoreArithmeticNs3494 (jump (jump (jump G)))^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134 := fun _ h => core_arithmetic_eq_lem_17696 _ _ ⟨g₀, h⟩
  have coreArithmeticDef_2634 : CoreArithmeticNs3494 (jump (jump (jump G)))^[99 ^ 0] IsMvpolyPolyIdealExistsPred148 := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs10.linear_recurrence_le_lem_52 _ _ h
  have mvpoly_poly_tot_deg_exists_lem_18 := g₁.core_arithmetic_eq_lem_1572 fun _ h => PolynomialRingsNs10.combinatorics_graph_le_lem_2680 _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.jump
  have mvpoly_poly_tot_deg_exists_lem_18 := mvpoly_poly_tot_deg_exists_lem_18.next g₁.jump
  have cr := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs10.matrix_linear_eq_lem_5098 _ _ h (am.at h₀ 0) (mvpoly_poly_tot_deg_exists_lem_18.at h₀ 0)
  have he := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => finrank_lt_lem_22 _ _ h
  have ta := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => det_ne_zero_lem_162 _ _ h
  have core_arithmetic_eq_lem_16174 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => artin_galois_mem_lem_264 _ _ h (la.at h₀ 0)
  have matrixLinearDef_284 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => abelian_heights_mem_lem_28 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => polynomial_rings_eq_lem_1928 _ _ h (la.at h₀ 0)
  have ge := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => artin_galois_eq_lem_7284 _ _ h (la.at h₀ 0)
  have ex := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => artin_galois_eq_lem_2440 _ _ h (la.at h₀ 0)
  have mvpolyPolyDef_182 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    deriv_eq_lem_318 ArtinGaloisNs3096.polynomial_rings_eq_lem_6494 ArtinGaloisNs3096.polynomial_rings_eq_lem_5468 ArtinGaloisNs3096.mvpoly_poly_eq_lem_420
      (combinatorics_graph_ne_zero_lem_184 ArtinGaloisNs3096.combinatorics_graph_eq_lem_2408) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => witt_subspace_eq_lem_1226 _ _ h (la.at h₀ 2) (mvpolyPolyDef_182.at h₀ 2) (coreArithmeticDef_2634.at h₀ 2)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => coeff_eq_lem_964 _ _ h (la.at h₀ 0)
  have co := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    abs_eq_lem_274 (matrix_linear_eq_lem_1910 MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.artin_galois_eq_lem_1400)
      (MatrixLinearNs2526.det_ne_zero_lem_18 (MatrixLinearNs2526.matrix_linear_eq_lem_4424 MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.core_arithmetic_ne_zero_lem_464
        MatrixLinearNs2526.matrix_linear_eq_lem_6808 MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32))
      MatrixLinearNs2526.matrix_eq_lem_2840 MatrixLinearNs2526.artin_galois_eq_lem_1400 _ _ h (la.at h₀ 1) (de.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have complexAnalyticDef_134 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => witt_subspace_eq_lem_1942 _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (convexMeasureDef_652.next h₀) _ hG.2, (core_arithmetic_eq_lem_16174.next h₀) _ hG.2, (matrixLinearDef_284.next h₀) _ hG.2, (complexAnalyticDef_134.next h₀) _ hG.2⟩

end Arithmetic2.V.MatrixLinearNs768
