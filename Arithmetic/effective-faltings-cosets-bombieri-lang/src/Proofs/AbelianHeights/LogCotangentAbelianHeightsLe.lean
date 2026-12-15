module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.WittSubspace.AbelianHeightsStateNsArtinGaloisNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem abelian_heights_le_lem_1150 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_step_hyp_55074, hj⟩ := matrix_eq_zero_lem_168
  obtain ⟨-, -, -, hmono, -, -, -, -, h_step_hyp_40984, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G h_step_hyp_55074
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump G b' := h_step_hyp_40984 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem abelian_heights_eq_lem_410 : WittSubspaceNs874 := by
  intro G G' matrix_eq_zero_lem_168 hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind log_height_finrank_log_le_lem_8 h_sum_hyp_218 hq h_step_hyp_59752 h_step_hyp_260 hf h_step_hyp_5298
  classical
  let X : WittSubspaceNs874.AbelianHeightsStateNs r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.MatrixLinearNs104 g := ⟨hcard, hgen, hind, log_height_finrank_log_le_lem_8, h_sum_hyp_218, hq, h_step_hyp_59752, h_step_hyp_260, hf, h_step_hyp_5298⟩
  obtain ⟨h, hb, hW, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := X.fin_place_log_height_le_of_mvpoly_poly_lem matrix_eq_zero_lem_168.1 hT hX
  refine ⟨h, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ ℤ _ _ h h).1 (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (supp_coeff_le_of_mvpoly_poly_lem_80 F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end Corollaries.LogCotangent
