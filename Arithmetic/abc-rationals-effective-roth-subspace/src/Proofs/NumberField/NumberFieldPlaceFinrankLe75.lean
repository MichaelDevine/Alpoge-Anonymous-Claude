import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero7
import Proofs.NumberField.NumberFieldMvpolyFinrank128

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open _root_.NumberField Module

private theorem aux_le_lem_3448 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem finrank_log_ne_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133
        F ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y / finrank ℚ F + r * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 α ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y / r + finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h_step_54600 := aux_le_lem_3448 F
  have hN := (finrank_le_lem_39 y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (aux_sym_4393 y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have h_step_47391 : ∀ w, (r : ℝ) * g w = aux_sym_4393 y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have h_step_5538 : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (aux_sym_4393 y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, place_log_eq_lem_3 y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, aux_sym_4691, hζ⟩ := place_exp_ne_zero_of_number_field_lem (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, h_step_5538, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast aux_sym_4691
  have h_step_13026 : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have h_step_41963 : ∀ w, Real.log (w (ζ : F)) ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (h_step_13026 w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, h_step_779⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (aux_sym_5167.aux_sym_349.aux_sym_7133 F + g w) := ⟨_, fun _ ↦ rfl⟩
  have h_step_22640 : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [h_step_779]
    exact sub_nonpos.2 (h_step_41963 w)
  have h_step_44362 : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h_step_22640 w)
  have h_step_20572 : aux_sym_4393 ζ = finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * aux_sym_5167.aux_sym_349.aux_sym_7133 F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [h_step_779]; ring
    rw [← place_log_eq_lem_3 ζ aux_sym_4691, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h_step_5538, ← Finset.sum_mul, hm, add_zero]
  have h_step_55560 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ h_step_44362 w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (h_step_22640 w)).trans_eq (one_mul _)
  have h_step_52458 : aux_sym_4393 ζ ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
    rw [h_step_20572]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ h_step_44362 w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have h_step_29957 : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 aux_sym_4691)
  have h_step_23487 : Real.log |(s : ℝ)| = aux_sym_4393 ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, h_step_29957, h_step_23487 ▸ h_step_52458, ?_, ?_⟩
  · refine le_of_place_exp_lem_3 _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le h_step_54600)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (h_step_13026 w) r)),
      Real.log_mul hwy.ne' (pow_pos (h_step_13026 w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (h_step_41963 w) hr'.le
    rw [mul_add, h_step_47391] at h
    linear_combination h
  · refine le_of_place_exp_lem_3 _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le h_step_54600)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← h_step_29957, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have h_step_428 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have h_step_34304 : Real.log (w (α : F)) = aux_sym_4393 ζ - Real.log (w (ζ : F)) := by
      rw [← h_step_23487, ← hw, Real.log_mul (h_step_13026 w).ne' h_step_428.ne']
      ring
    have h_step_41195 : -g w ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - aux_sym_4393 y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination log_le_of_place_lem_21 y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp h_step_428, h_step_34304, h_step_20572]
    linear_combination h_step_55560 w + h_step_41195 + h_step_54600 + h_step_779 w

end aux_sym_4781.AuxNs3872
