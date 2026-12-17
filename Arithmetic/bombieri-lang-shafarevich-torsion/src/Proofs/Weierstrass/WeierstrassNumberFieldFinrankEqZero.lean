module

public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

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

theorem aux_lem_3993 : auxDef_13046 := by
  intro A hH d F _ _ hd S W hΔ hS
  have aux_sym_5952 := hH d 0 F hd W hΔ
  have h_step_53754 : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [h_step_53754] at aux_sym_5952
  have hT := finrank_ideal_le_of_weierstrass_lem_3 hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((auxDef_8322 A d : ℕ) : ℝ) = (auxDef_13226 A d 0 : ℝ) := rfl
  have h7 : 7 * logTameCond_2 W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * logTameCond_2 W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end AuxNs3019
