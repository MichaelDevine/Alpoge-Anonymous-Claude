import Proofs.CoreArithmetic.MatrixLinearDefsNsCoreArithmetic2590
import Proofs.SchemesCurves.SchemesCurvesNs12SchemesCurvesExists

namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open MilnorWood Module CoreArithmeticNs2162.MatrixLinearDefsNs

theorem matrixDef_20 : FinrankStruct4 :=
  have pull := WittSubspaceWeightsNs4.matrix_linear_eq_lem_7854 Genus.PolynomialRingsNs50.card_le_lem_4
  core_arithmetic_prop_lem_2590.val_fld_714 WittSubspaceWeightsNs4.MatrixLinearNs858
    (core_arithmetic_prop_lem_2590.val_fld_3754 pull WittSubspaceWeightsNs4.witt_subspace_eq_lem_3162 core_arithmetic_prop_lem_2590.val_fld_6438 core_arithmetic_prop_lem_2590.clear)
    (core_arithmetic_prop_lem_2590.val_fld_3930 pull WittSubspaceWeightsNs4.core_arithmetic_eq_lem_9478 WittSubspaceWeightsNs4.core_arithmetic_eq_lem_3124 WittSubspaceWeightsNs4.convex_measure_eq_lem_1908 core_arithmetic_prop_lem_2590.clear)

theorem core_arithmetic_eq_lem_6246 (hG : AbelianHeightsStateNs.CoreArithmeticStruct36) (hE : IsSchemesCurvesIffPred42) : FinrankStruct100 := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.val_fld_3682 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.core_arithmetic_eq_lem_8334 F P j hj
  have := CoreArithmeticNs2162.SchemesCurvesNs8.combinatorics_graph_eq_lem_3814 hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, core_arithmetic_eq_lem_15176, hk⟩ := inj_exists_lem_10 hG hE σ hj hI
  have val_fld_2332 : WittSubspaceWeightsNs4.CoreArithmeticEchelonNs g (regularOff j') := by
    rw [L.ring, ← hgen]
    exact (core_arithmetic_prop_lem_2590.val_fld_158 hG.cells WittSubspaceWeightsNs4.MatrixLinearNs858 F E _ 0 _ Fin.elim0 hA.2).1
  have key := matrixDef_20 E g n m _ χ _ hg hm val_fld_2332 (finrank_prop_of_ideal_lem WittSubspaceWeightsNs4.MatrixLinearNs858 L.ring hA.2.1 hk
    (h F P j I S hd hgen ((schemes_curves_eq_lem_1112 hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.core_arithmetic_eq_lem_5060 E σ.C σ.x j' n m σ.y χ _ L.above hm core_arithmetic_eq_lem_15176]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h_finrank_hyp_4 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_finrank_hyp_4, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem core_arithmetic_eq_lem_9324 : CoreArithmeticNs3074 → AbelianHeightsStateNs.CoreArithmeticStruct36 → AbelianHeightsStateNs.WittSubspaceNs1034 → FinrankStruct100 := fun s hG _ =>
  core_arithmetic_eq_lem_6246 hG (s.val_fld_5066 hG.toPolynomialRingsStruct232 (s.val_fld_608 hG.toPolynomialRingsStruct232))

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
