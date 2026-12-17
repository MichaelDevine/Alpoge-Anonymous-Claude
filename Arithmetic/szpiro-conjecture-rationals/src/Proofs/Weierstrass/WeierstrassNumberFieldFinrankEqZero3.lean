module

public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2

public section

namespace AuxNs3019

open aux_sym_4157 Height IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma eq_zero_of_weierstrass_lem_2 {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : aux_sym_708 v W = 0) : aux_sym_164 v W = 0 := by
  simp [aux_sym_164, h]

private lemma le_of_weierstrass_lem_22 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    aux_sym_164 v W ≤ 2 := by
  unfold aux_sym_164
  split_ifs <;> norm_num

private lemma finrank_ideal_le_of_weierstrass_lem_3 {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, aux_sym_708 v W = 0) :
    logTameCond_2 W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logTameCond_2
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_weierstrass_lem_22 v W)
      (log_natCast_nonneg _)
  · intro v aux_sym_6589
    by_contra h_step_36671
    exact aux_sym_6589 (by simp [eq_zero_of_weierstrass_lem_2 (hS v h_step_36671)])

theorem aux_lem_17990 : auxDef_7578 := by
  intro aux_sym_5952 F _ _ S
  obtain ⟨A, hA⟩ := aux_sym_5952 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  change logHeight₁ (aux_sym_4971 W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (aux_sym_4971 W) / finrank ℚ F = ht (aux_sym_4971 W) := rfl
    _ ≤ (6 + 1) * logTameCond_2 W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact finrank_ideal_le_of_weierstrass_lem_3 hS

end AuxNs3019
