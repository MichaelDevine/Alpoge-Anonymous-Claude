module
public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

@[expose] public section

namespace Arithmetic2.AbelianHeights

open NumberField Module

theorem core_arithmetic_prop_lem_1978 (h : GaloisIdealNormIdealStruct4) :
    IsGaloisIdealDiscrExistsPred := by
  intro D d
  refine ⟨Real.log D, ?_⟩
  intro F L _ _ _ _ _ _ hd hD S hS
  classical
  have h_mem_hyp_3428 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_step_hyp_29526 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw coeff_ne_zero_of_val_lem hnot =>
    hS w hw coeff_ne_zero_of_val_lem (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, coeff_ne_zero_of_val_lem⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_mem_hyp_3428 h_step_hyp_29526
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_finrank_hyp_4 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_eq_hyp_4166 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_finrank_hyp_62 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_abs_hyp_98 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_finrank_hyp_4]
    push_cast
    ring
  have h_log_abs_hyp_6 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_abs_hyp_98, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_card_le_hyp_258 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [h_finrank_hyp_62] at key
  push_cast at key
  rw [h_log_abs_hyp_6, h_finrank_hyp_62]
  push_cast
  have h_finrank_lt_hyp_14 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_eq_hyp_4166
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have matrix_linear_eq_lem_5150 : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [matrix_linear_eq_lem_5150]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left h_card_le_hyp_258 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem core_arithmetic_prop_lem_116 (h₁ : GaloisIdealFinrankStruct) (h₂ : IdealStruct70)
    (h₃ : IdealPrimeStruct42) (h₄ : IdealPrimeStruct66) (h₅ : IsArtinGaloisEqPred898)
    (h₆ : IsArtinGaloisEqPred2186) (h₇ : IsArtinGaloisEqPred1068) : IsGaloisIdealDiscrExistsPred :=
  core_arithmetic_prop_lem_1978 (h₇ (h₆ (h₅ h₁ h₂ h₃ h₄)))

end Arithmetic2.AbelianHeights
