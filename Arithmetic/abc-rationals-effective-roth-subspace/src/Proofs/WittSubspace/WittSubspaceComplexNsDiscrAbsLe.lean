import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceComplexNsInfPlaceExp
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open _root_.NumberField Module

private theorem discr_abs_le_lem_10 (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem finrank_log_abs_exists_lem {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
        F ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 α ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y / r + finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h_le_hyp_15032 := discr_abs_le_lem_10 F
  have hN := (finrank_le_lem_138 y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (logNorm y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have h_step_hyp_53530 : ∀ w, (r : ℝ) * g w = logNorm y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have h_sum_hyp_30 : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (logNorm y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, inf_place_log_eq_of_sum_lem y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, prop_fld_972, hζ⟩ := inf_place_exp_le_of_ideal_norm_lem_2 (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, h_sum_hyp_30, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prop_fld_972
  have h_lt_hyp_498 : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have h_step_hyp_47468 : ∀ w, Real.log (w (ζ : F)) ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (h_lt_hyp_498 w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, h_weighted_homog_hyp⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + g w) := ⟨_, fun _ ↦ rfl⟩
  have h_lt_hyp_894 : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [h_weighted_homog_hyp]
    exact sub_nonpos.2 (h_step_hyp_47468 w)
  have h_step_hyp_50124 : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h_lt_hyp_894 w)
  have h_step_hyp_23252 : logNorm ζ = finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [h_weighted_homog_hyp]; ring
    rw [← inf_place_log_eq_of_sum_lem ζ prop_fld_972, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h_sum_hyp_30, ← Finset.sum_mul, hm, add_zero]
  have h_sum_hyp_370 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ h_step_hyp_50124 w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (h_lt_hyp_894 w)).trans_eq (one_mul _)
  have h_step_hyp_59286 : logNorm ζ ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
    rw [h_step_hyp_23252]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ h_step_hyp_50124 w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have h_step_hyp_33994 : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 prop_fld_972)
  have h_log_abs_hyp_12 : Real.log |(s : ℝ)| = logNorm ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, h_step_hyp_33994, h_log_abs_hyp_12 ▸ h_step_hyp_59286, ?_, ?_⟩
  · refine witt_subspace_le_of_inf_place_exp_lem_4 _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le h_le_hyp_15032)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (h_lt_hyp_498 w) r)),
      Real.log_mul hwy.ne' (pow_pos (h_lt_hyp_498 w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (h_step_hyp_47468 w) hr'.le
    rw [mul_add, h_step_hyp_53530] at h
    linear_combination h
  · refine witt_subspace_le_of_inf_place_exp_lem_4 _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le h_le_hyp_15032)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← h_step_hyp_33994, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have h_step_hyp_538 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have h_step_hyp_38832 : Real.log (w (α : F)) = logNorm ζ - Real.log (w (ζ : F)) := by
      rw [← h_log_abs_hyp_12, ← hw, Real.log_mul (h_lt_hyp_498 w).ne' h_step_hyp_538.ne']
      ring
    have h_step_hyp_46626 : -g w ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - logNorm y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination log_le_of_inf_place_lem_22 y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp h_step_hyp_538, h_step_hyp_38832, h_step_hyp_23252]
    linear_combination h_sum_hyp_370 w + h_step_hyp_46626 + h_le_hyp_15032 + h_weighted_homog_hyp w

end ExplicitBounds.WittSubspaceComplexNs
