import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldPlaceFinrankLe73
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero7
import Proofs.NumberField.NumberFieldMvpolyFinrank128

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open _root_.NumberField Module

private theorem ideal_log_le_lem_6 {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem finrank_ideal_ne_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 c ≤ aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 a ≤ aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F + B ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (c - a) ≤ aux_sym_4157.ht X +
          aux_sym_5167.aux_sym_349.aux_sym_7133 F + B + 1 ∧
      finrank ℚ F * (aux_sym_4157.ht X - B) ≤ aux_sym_4393 c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_step_54600 : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold aux_sym_5167.aux_sym_349.aux_sym_7133
    linarith
  obtain ⟨a', c', hc', h_step_12156⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, aux_sym_5952⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have h_step_37921 : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← aux_sym_5952]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ h_step_37921 (by rw [h, Ideal.bot_mul])
  have h_step_35628 : J ≠ ⊥ := fun h ↦ h_step_37921 (by rw [h, Ideal.mul_bot])
  have h_step_18732 : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h_step_35628)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h_step_14704 : 0 ≤ L := hL ▸ ideal_log_le_lem_6 h_step_35628
  have h_step_931 : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F + L / finrank ℚ F := add_nonneg h_step_54600 (div_nonneg h_step_14704 hd.le)
  have hnorm : aux_sym_4393 c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [ideal_log_eq_lem_3, aux_sym_5952, map_mul, Nat.cast_mul, Real.log_mul _ h_step_18732.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_step_43670 := place_finrank_of_number_field_lem_3 F a' c' hc0
  rw [h_step_12156, hnorm, hS] at h_step_43670
  obtain ⟨c, h_step_15598, hc, h_step_19795⟩ := place_exp_ne_zero_of_number_field_lem J h_step_35628
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_step_931,
        ← hL, Real.exp_log h_step_18732]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| aux_sym_5952 ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) h_step_15598
    refine ⟨a, ?_⟩
    rw [← h_step_12156, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have h_step_3605 : aux_sym_5167.aux_sym_349.aux_sym_2211 c ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F + L / finrank ℚ F :=
    le_of_place_exp_lem_3 c hs fun w ↦ by
      rw [Real.exp_add]; exact h_step_19795 w
  have h_step_4609 : aux_sym_5167.aux_sym_349.aux_sym_2211 a ≤ B + (aux_sym_5167.aux_sym_349.aux_sym_7133 F + L / finrank ℚ F) :=
    le_of_place_exp_lem_3 a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (h_step_19795 w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have h_step_49325 := place_finrank_of_number_field_lem_3 F a c hc
  rw [hac, hS] at h_step_49325
  have h_step_55249 := ideal_log_le_lem_6 (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have h_step_16341 := (finrank_le_lem_39 c hc).2
  have hdc := mul_le_mul_of_nonneg_left h_step_3605 hd.le
  rw [mul_add, h_step_931] at hdc
  have hsub := aux_le_lem_6634 c (-a)
  rw [aux_eq_lem_4033, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have h_step_30822 : ℓ ≤ aux_sym_4157.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (aux_sym_5167.aux_sym_349.aux_sym_2211 c) (aux_sym_5167.aux_sym_349.aux_sym_2211 a) ≤ aux_sym_4157.ht X + aux_sym_5167.aux_sym_349.aux_sym_7133 F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end aux_sym_4781.AuxNs3872
