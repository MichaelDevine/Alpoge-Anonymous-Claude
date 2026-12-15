module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphLePart2

@[expose] public section

namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

private theorem abs_eq_zero_lem_390 {a b : ℕ} (h : a ≤ b) : torsionBound a ≤ torsionBound b := by
  unfold torsionBound
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem sum_le_lem_978 (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem core_arithmetic_lt_lem_318 : IsArtinGaloisEqPred1938 := by
  intro A C hInt hH h_eq_hyp_244 hA hC K _ _ N M n α P hd hn hinj coeff_ne_zero_of_val_lem hα hgen IsPolyCoeffNatDegLePred6 matrix_linear_eq_lem_10524 r m hr hm hz m'
  have hL : 0 < skolemPeriod N := Nat.factorial_pos _
  obtain ⟨Lt, h_step_hyp_52794, h_le_hyp_12380, h_step_hyp_14332⟩ := combinatorics_graph_eq_lem_5240 K
  have log_height_le_lem_26 : Lt ∣ skolemPeriod N := Nat.dvd_factorial h_step_hyp_52794 (h_le_hyp_12380.trans (abs_eq_zero_lem_390 hd))
  have h_step_hyp_30220 : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ skolemPeriod N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := log_height_le_lem_26
    rw [hq, pow_mul, h_step_hyp_14332 ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, h_ne_zero_hyp_604, h_step_hyp_19510, h_log_hyp_264, hQb, heq⟩ :=
    h_eq_hyp_244 K N M (skolemPeriod N) (coreArithmeticDef_1886 N M) n α P hn hinj coeff_ne_zero_of_val_lem hα IsPolyCoeffNatDegLePred6 matrix_linear_eq_lem_10524 hL h_step_hyp_30220 r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [expPolySum]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ coreArithmeticDef_156 N M := by
    unfold coreArithmeticDef_156 coreArithmeticDef_390 coreArithmeticDef_1886
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have h_le_hyp_12870 : (1 : ℝ) ≤ coreArithmeticDef_156 N M := by exact_mod_cast hR1
  have h_abs_hyp_162 : (coreArithmeticDef_2426 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold coreArithmeticDef_2426 at h_abs_hyp_162
  push_cast at h_abs_hyp_162
  by_cases core_arithmetic_eq_lem_7230 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (coreArithmeticDef_156 N M) (Q ⟨0, hpos⟩) (h_ne_zero_hyp_604 _) h_le_hyp_12870 (hQb _) m (core_arithmetic_eq_lem_7230 _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (sumDef_452 A N : ℝ) * (1 + skolemPeriod N * (M + 1) + N * coreArithmeticDef_156 N M +
      sumDef_618 C N * (M + 2)) := by positivity
    linarith
  · push Not at core_arithmetic_eq_lem_7230
    have hb := hA n' N _ K rfl β Q hβ (fun i => (h_step_hyp_19510 i).le) m
      (by simpa [expPolySum] using hz) core_arithmetic_eq_lem_7230
    have diff_on_diff_exists_lem_8 : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : formHeight β ≤ skolemPeriod N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) h_log_hyp_264).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8 _ (by positivity)) (by positivity)
    have h2 : ∑ i, formHeight (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (coreArithmeticDef_156 N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (coreArithmeticDef_156 N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ h_le_hyp_12870 fun j => hQb i j).trans (diff_on_diff_exists_lem_8 _ (by linarith))
        _ = n' * (coreArithmeticDef_156 N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ sumDef_618 C N * (M + 2 : ℝ) := by
      have hα' : formHeight α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (diff_on_diff_exists_lem_8 _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ sumDef_618 C N := by
        exact_mod_cast sum_le_lem_978 C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ sumDef_452 A N := by
      exact_mod_cast sum_le_lem_978 (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + coeffSumPolyDef N β Q + Real.log |(discr K : ℝ)|) ≤
        (sumDef_452 A N : ℝ) * (1 + skolemPeriod N * (M + 1) + N * coreArithmeticDef_156 N M +
      sumDef_618 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold coeffSumPolyDef; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end Arithmetic2.Roth.Subspace2
