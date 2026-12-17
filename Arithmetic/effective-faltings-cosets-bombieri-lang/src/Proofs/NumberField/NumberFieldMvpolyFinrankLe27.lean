module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq19

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_10398 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_step_48755, hj⟩ := aux_sym_5952
  obtain ⟨-, -, -, hmono, -, -, -, -, h_step_36199, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G h_step_48755
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ aux_sym_1727 G b' := h_step_36199 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem aux_lem_4454 : AuxNs4994 := by
  intro G G' aux_sym_5952 hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind aux_sym_2965 h_step_35907 hq h_step_52872 h_step_206 hf h_step_4656
  classical
  let X : AuxNs4994.AuxNs409 r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.AuxNs327 g := ⟨hcard, hgen, hind, aux_sym_2965, h_step_35907, hq, h_step_52872, h_step_206, hf, h_step_4656⟩
  obtain ⟨h, hb, hW, aux_sym_7917⟩ := X.aux_lem_24525 aux_sym_5952.1 hT hX
  refine ⟨h, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ ℤ _ _ h h).1 (aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (aux_sym_7917 F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end AuxNs3019.AuxNs3294
