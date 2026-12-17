module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70
public import Proofs.NumberField.NumberFieldPolyFinrankLe18

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

private theorem aux_le_lem_8756 {a b : ℕ} (h : a ≤ b) : auxDef_661 a ≤ auxDef_661 b := by
  unfold auxDef_661
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem finset_sum_le_lem_85 (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem aux_lem_12681 : auxDef_12256 := by
  intro A C hInt hH h_step_1523 hA hC K _ _ N M n α P hd hn hinj aux_sym_8036 hα hgen aux_sym_8921 aux_sym_8282 r m hr hm hz m'
  have hL : 0 < skolemPeriod_2 N := Nat.factorial_pos _
  obtain ⟨Lt, h_step_46743, h_step_44441, h_step_12634⟩ := aux_lem_27684 K
  have aux_sym_2075 : Lt ∣ skolemPeriod_2 N := Nat.dvd_factorial h_step_46743 (h_step_44441.trans (aux_le_lem_8756 hd))
  have h_step_26671 : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ skolemPeriod_2 N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := aux_sym_2075
    rw [hq, pow_mul, h_step_12634 ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, h_step_17208, h_step_17269, h_step_27026, hQb, heq⟩ :=
    h_step_1523 K N M (skolemPeriod_2 N) (auxDef_9006 N M) n α P hn hinj aux_sym_8036 hα aux_sym_8921 aux_sym_8282 hL h_step_26671 r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [expPolySum_2]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ auxDef_490 N M := by
    unfold auxDef_490 auxDef_1790 auxDef_9006
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have h_step_46246 : (1 : ℝ) ≤ auxDef_490 N M := by exact_mod_cast hR1
  have h_step_53201 : (auxDef_11828 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold auxDef_11828 at h_step_53201
  push_cast at h_step_53201
  by_cases aux_sym_3246 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (auxDef_490 N M) (Q ⟨0, hpos⟩) (h_step_17208 _) h_step_46246 (hQb _) m (aux_sym_3246 _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (finsetSumDef_102 A N : ℝ) * (1 + skolemPeriod_2 N * (M + 1) + N * auxDef_490 N M +
      finsetSumDef_154 C N * (M + 2)) := by positivity
    linarith
  · push Not at aux_sym_3246
    have hb := hA n' N _ K rfl β Q hβ (fun i => (h_step_17269 i).le) m
      (by simpa [expPolySum_2] using hz) aux_sym_3246
    have aux_sym_5417 : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : aux_sym_9179 β ≤ skolemPeriod_2 N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) h_step_27026).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (aux_sym_5417 _ (by positivity)) (by positivity)
    have h2 : ∑ i, aux_sym_9179 (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (auxDef_490 N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (auxDef_490 N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ h_step_46246 fun j => hQb i j).trans (aux_sym_5417 _ (by linarith))
        _ = n' * (auxDef_490 N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ finsetSumDef_154 C N * (M + 2 : ℝ) := by
      have hα' : aux_sym_9179 α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (aux_sym_5417 _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ finsetSumDef_154 C N := by
        exact_mod_cast finset_sum_le_lem_85 C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ finsetSumDef_102 A N := by
      exact_mod_cast finset_sum_le_lem_85 (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + aux_sym_6448 N β Q + Real.log |(discr K : ℝ)|) ≤
        (finsetSumDef_102 A N : ℝ) * (1 + skolemPeriod_2 N * (M + 1) + N * auxDef_490 N M +
      finsetSumDef_154 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold aux_sym_6448; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end aux_sym_5167.AuxNs191.AuxNs380
