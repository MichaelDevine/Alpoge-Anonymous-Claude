module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518 Arithmetic2.PolynomialRingsNs264
  Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs32

namespace AbelianHeightsNs368

theorem abelian_heights_prop_lem_466 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang.IsMvpolyPolyLogHeightExistsPred46 G)
    (hV : IsWittSubspaceEqPred666 G) : LangVojtaWith G' := by
  intro g P T m f h_step_hyp_48964 h_step_hyp_39358 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := submoduleDef_2 hS h_step_hyp_48964 hind
  obtain ⟨g', hg', hgg', h_le_hyp_14108⟩ := schemes_curves_exists_lem_136 hL.1 g
  have ideal_iff_lem_88 : m ≤ g := by have := h_step_hyp_48964.2.1; omega
  obtain ⟨e1, e2, -, -, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := core_arithmetic_le_lem_104 (d := finrank ℚ F) hL ideal_iff_lem_88 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (abelian_heights_prop_lem_178 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (polynomial_rings_prop_lem_1628 hgg' h_step_hyp_48964) h_step_hyp_39358
      (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_14108 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (abelian_heights_prop_lem_178 e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := abelian_heights_le_lem_1082 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (abelian_heights_le_lem_486 (G' g) hA (abelian_heights_le_lem_446 P y) hX hY (by exact_mod_cast matrix_linear_eq_lem_8308)).trans ?_
  have h_le_hyp_4022 := discr_log_abs_le_lem_36 F
  have h_finrank_le_hyp_76 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast core_arithmetic_eq_lem_18972
  have h7 := mul_le_mul_of_nonneg_right h_finrank_le_hyp_76 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h_dvd_hyp_98 : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le h_le_hyp_4022
  nlinarith

theorem abelian_heights_prop_lem_612 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang.IsMvpolyPolyLogHeightExistsPred46 G)
    (hV : IsMvpolyPolyLogHeightLePred6 G) : IsWittSubspaceEqPred1030 G' := by
  intro g P T m f h_step_hyp_48964 h_step_hyp_39358 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := submoduleDef_2 hS h_step_hyp_48964 hind
  obtain ⟨g', hg', hgg', h_le_hyp_14108⟩ := schemes_curves_exists_lem_136 hL.1 g
  have ideal_iff_lem_88 : m ≤ g := by have := h_step_hyp_48964.2.1; omega
  obtain ⟨-, -, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := core_arithmetic_le_lem_104 (d := finrank ℚ F) hL ideal_iff_lem_88 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (abelian_heights_prop_lem_178 (show G (2 * g) ≤ wittSubspaceDef_390 G' g (finrank ℚ F) from matrix_linear_eq_lem_9940) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (polynomial_rings_prop_lem_1628 hgg' h_step_hyp_48964) h_step_hyp_39358
      (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_14108 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (abelian_heights_prop_lem_178 (show wittSubspaceDef_390 G g' (finrank ℚ F) ≤ wittSubspaceDef_390 G' g (finrank ℚ F) from matrix_linear_eq_lem_662) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := abelian_heights_le_lem_1082 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (abelian_heights_le_lem_486 (G' g) hA (abelian_heights_le_lem_446 P y) hX hY (by exact_mod_cast matrix_linear_eq_lem_8308)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (discr_log_abs_le_lem_36 F) (Nat.cast_nonneg _)
  have h_le_hyp_702 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast matrix_linear_eq_lem_8308
  have h_finrank_le_hyp_76 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast core_arithmetic_eq_lem_18972
  have h7 := mul_le_mul_of_nonneg_right h_le_hyp_702 hd
  nlinarith

end AbelianHeightsNs368

theorem abelian_heights_eq_lem_3146 : AbelianHeightsNs368 := fun _ _ hL hS => ⟨AbelianHeightsNs368.abelian_heights_prop_lem_466 hL hS, AbelianHeightsNs368.abelian_heights_prop_lem_612 hL hS⟩

end Arithmetic2.DivisorialModels
