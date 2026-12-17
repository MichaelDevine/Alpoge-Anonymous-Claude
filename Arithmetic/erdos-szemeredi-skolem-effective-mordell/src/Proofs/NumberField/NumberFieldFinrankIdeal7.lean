module
public import Proofs.Galois.GaloisNumberFieldTrace

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

theorem aux_lem_16648 (h : galoisNumberFieldFinrankDef_17) :
    galoisNumberFieldFinrankDef_18 := by
  intro D d
  refine ⟨Real.log D, ?_⟩
  intro F L _ _ _ _ _ _ hd hD S hS
  classical
  have h_step_44525 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_step_26093 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw aux_sym_8036 hnot =>
    hS w hw aux_sym_8036 (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, aux_sym_8036⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_step_44525 h_step_26093
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_step_7012 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_step_23571 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_step_48615 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_step_36814 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_step_7012]
    push_cast
    ring
  have h_step_19180 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_step_36814, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_step_31351 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [h_step_48615] at key
  push_cast at key
  rw [h_step_19180, h_step_48615]
  push_cast
  have h_step_17363 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_step_23571
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have aux_sym_4200 : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [aux_sym_4200]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left h_step_31351 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem aux_lem_1046 (h₁ : galoisNumberFieldTraceDef) (h₂ : numberFieldTraceIdealDef)
    (h₃ : numberFieldIdealAlgHomDef_4) (h₄ : numberFieldIdealAlgHomDef_6) (h₅ : auxDef_5587)
    (h₆ : auxDef_13759) (h₇ : auxDef_6838) : galoisNumberFieldFinrankDef_18 :=
  aux_lem_16648 (h₇ (h₆ (h₅ h₁ h₂ h₃ h₄)))

end aux_sym_5167.aux_sym_6953
