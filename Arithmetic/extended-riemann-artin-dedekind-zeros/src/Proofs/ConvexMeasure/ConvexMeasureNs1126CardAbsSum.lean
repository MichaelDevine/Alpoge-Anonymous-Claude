module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinDedekindLSeries.ConvexMeasureNs2206.ConvexMeasureNs1126

theorem card_abs_sum_exists_lem_2 {η' l : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) {f : ℝ → ℝ} (core_arithmetic_eq_zero_lem_46 : ∀ u, 0 ≤ f u)
    (matrix_eq_lem_224 : ∀ u, f u ≤ n) (matrix_eq_lem_1888 : ∀ u, u < 0 ∨ l ≤ u → f u = 0) (hst : IsConvexMeasureExistsPred66 η' f)
    (matrix_eq_zero_lem_168 : abs_le_lem_2052 η' f (-1) (⌈l / η'⌉ + 1) ≤ J) :
    ∃ (K : Finset ℝ) (Δ : ℝ → ℝ), K.card ≤ J ∧ (∀ t ∈ K, 0 ≤ t ∧ t ≤ l ∧ |Δ t| ≤ n) ∧
      ∀ x, f x = ∑ t ∈ K, if t ≤ x then Δ t else 0 := by
  classical
  obtain ⟨MatrixLinearNs996, val_fld_4070⟩ : ∃ MatrixLinearNs996 : ℕ, MatrixLinearNs996 = ⌈l / η'⌉₊ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (Finset.range (MatrixLinearNs996 + 1)).filter
      (fun i : ℕ => f ((i : ℝ) * η') ≠ f ((i : ℝ) * η' - η')) := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ I ↔ i < MatrixLinearNs996 + 1 ∧ f ((i : ℝ) * η') ≠ f ((i : ℝ) * η' - η') := by
    intro i
    rw [hI, Finset.mem_filter, Finset.mem_range]
  have h_ne_zero_hyp_1648 : η' ≠ 0 := hη.ne'
  have hneg : f (-η') = 0 := matrix_eq_lem_1888 _ (Or.inl (neg_neg_of_pos hη))
  have hle : ∀ i ∈ I, (i : ℝ) * η' ≤ l := by
    intro i hi
    have coeff_ne_zero_of_val_lem := ((hmem i).mp hi).2
    by_contra hlt
    push_neg at hlt
    have h1 : f ((i : ℝ) * η') = 0 := matrix_eq_lem_1888 _ (Or.inr hlt.le)
    by_cases h2 : l ≤ (i : ℝ) * η' - η'
    · exact coeff_ne_zero_of_val_lem (by rw [h1, matrix_eq_lem_1888 _ (Or.inr h2)])
    · push_neg at h2
      have hfl : ⌊l / η'⌋ = (i : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ hη]
          linarith
        · rw [div_lt_iff₀ hη]
          linarith
      have h3 := hst l
      rw [hfl, matrix_eq_lem_1888 l (Or.inr le_rfl)] at h3
      push_cast at h3
      apply coeff_ne_zero_of_val_lem
      rw [h1, show (i : ℝ) * η' - η' = η' * ((i : ℝ) - 1) by ring, ← h3]
  refine ⟨I.image fun i : ℕ => (i : ℝ) * η', fun t => f t - f (t - η'), ?_, ?_, ?_⟩
  ·
    refine Finset.card_image_le.trans (le_trans ?_ matrix_eq_zero_lem_168)
    unfold abs_le_lem_2052
    refine Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ) - 1) ?_ ?_
    · intro i hi
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have artin_galois_eq_lem_4524 := hle i hi'
      have coeff_ne_zero_of_val_lem := ((hmem i).mp hi').2
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      beta_reduce
      have h1 : (i : ℝ) ≤ l / η' := by
        rw [le_div_iff₀ hη]
        exact artin_galois_eq_lem_4524
      have h2 : ((i : ℤ) : ℝ) ≤ (⌈l / η'⌉ : ℝ) := by
        push_cast
        exact h1.trans (Int.le_ceil _)
      have h3 : (i : ℤ) ≤ ⌈l / η'⌉ := by exact_mod_cast h2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      intro heq
      apply coeff_ne_zero_of_val_lem
      rw [show ((i : ℝ) - 1) * η' = (i : ℝ) * η' - η' by ring,
        show ((i : ℝ) - 1 + 1) * η' = (i : ℝ) * η' by ring] at heq
      exact heq.symm
    · intro i _ j _ h
      simp only at h
      omega
  ·
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨mul_nonneg (Nat.cast_nonneg i) hη.le, hle i hi, ?_⟩
    show |f ((i : ℝ) * η') - f ((i : ℝ) * η' - η')| ≤ n
    have := core_arithmetic_eq_zero_lem_46 ((i : ℝ) * η')
    have := matrix_eq_lem_224 ((i : ℝ) * η')
    have := core_arithmetic_eq_zero_lem_46 ((i : ℝ) * η' - η')
    have := matrix_eq_lem_224 ((i : ℝ) * η' - η')
    rw [abs_le]
    constructor <;> linarith
  ·
    intro x
    have h_sum_mem_hyp_82 : ∑ i ∈ I, (if (i : ℝ) * η' ≤ x then f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') else 0) =
        ∑ i ∈ Finset.range (MatrixLinearNs996 + 1),
          (if (i : ℝ) * η' ≤ x then f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') else 0) := by
      rw [hI]
      refine Finset.sum_filter_of_ne fun i _ h => ?_
      intro heq
      apply h
      rw [heq, sub_self, ite_self]
    have h_eq_hyp_1326 : f x = ∑ i ∈ Finset.range (MatrixLinearNs996 + 1),
        (if (i : ℝ) * η' ≤ x then f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') else 0) := by
      by_cases hx : x < 0
      · rw [matrix_eq_lem_1888 x (Or.inl hx)]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg (not_le.mpr (hx.trans_le (mul_nonneg (Nat.cast_nonneg i) hη.le)))]
      · push_neg at hx
        have h_le_hyp_5432 : 0 ≤ x / η' := div_nonneg hx hη.le
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊x / η'⌋₊ := ⟨_, rfl⟩
        obtain ⟨k, hk⟩ : ∃ k : ℕ, k = min MatrixLinearNs996 m := ⟨_, rfl⟩
        have hiff : ∀ i : ℕ, (i : ℝ) * η' ≤ x ↔ i ≤ m := by
          intro i
          rw [hm, Nat.le_floor_iff h_le_hyp_5432, le_div_iff₀ hη]
        have h_closed_hyp_32 : (Finset.range (MatrixLinearNs996 + 1)).filter (fun i : ℕ => (i : ℝ) * η' ≤ x) =
            Finset.range (k + 1) := by
          ext i
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hiff]
          omega
        rw [← Finset.sum_filter, h_closed_hyp_32]
        have hD : ∀ i : ℕ, f ((i : ℝ) * η') - f ((i : ℝ) * η' - η') =
            f (((i + 1 : ℕ) : ℝ) * η' - η') - f ((i : ℝ) * η' - η') := by
          intro i
          rw [show ((i + 1 : ℕ) : ℝ) * η' - η' = (i : ℝ) * η' by push_cast; ring]
        rw [Finset.sum_congr rfl fun i _ => hD i,
          Finset.sum_range_sub (fun i : ℕ => f ((i : ℝ) * η' - η')) (k + 1)]
        rw [show ((k + 1 : ℕ) : ℝ) * η' - η' = (k : ℝ) * η' by push_cast; ring,
          show ((0 : ℕ) : ℝ) * η' - η' = -η' by push_cast; ring, hneg, sub_zero]
        by_cases hmN : m ≤ MatrixLinearNs996
        · have artin_galois_eq_lem_8704 : k = m := by omega
          rw [artin_galois_eq_lem_8704, hst x, ← Int.natCast_floor_eq_floor h_le_hyp_5432, ← hm]
          push_cast
          rw [mul_comm]
        · have h_le_hyp_13218 : k = MatrixLinearNs996 := by omega
          have val_fld_1682 : l ≤ (MatrixLinearNs996 : ℝ) * η' := by
            rw [← div_le_iff₀ hη, val_fld_4070]
            exact Nat.le_ceil _
          have hm1 : (m : ℝ) * η' ≤         x := (hiff m).mpr le_rfl
          have matrix_linear_eq_zero_lem_508 : ((MatrixLinearNs996 + 1 : ℕ) : ℝ) * η' ≤ (m : ℝ) * η' :=
            mul_le_mul_of_nonneg_right      (by exact_mod_cast (by omega : MatrixLinearNs996 + 1 ≤ m)) hη.le
          push_cast at matrix_linear_eq_zero_lem_508
          rw [h_le_hyp_13218, matrix_eq_lem_1888 x (Or.inr (by linarith)), matrix_eq_lem_1888 _ (Or.inr val_fld_1682)]
    rw [Finset.sum_image fun i _ j _ h => by exact_mod_cast mul_right_cancel₀ h_ne_zero_hyp_1648 h]
    exact h_eq_hyp_1326.trans h_sum_mem_hyp_82.symm

theorem integrable_exp_le_lem (t D a b : ℝ) :
    IntervalIntegrable (fun x => (if t ≤ x then D else 0) * Real.exp (-x)) MeasureTheory.volume a b := by
  have h_eq_hyp_9734 : (fun x : ℝ => (if t ≤ x then D else 0) * Real.exp (-x)) =
      Set.indicator (Set.Ici t) (fun x => D * Real.exp (-x)) := by
    funext x
    by_cases h : t ≤ x <;> simp [Set.indicator_apply, h]
  rw [h_eq_hyp_9734, intervalIntegrable_iff]
  have hc : Continuous fun x : ℝ => D * Real.exp (-x) := by fun_prop
  exact (intervalIntegrable_iff.mp (hc.intervalIntegrable a b)).indicator measurableSet_Ici

theorem exp_integral_le_lem_12 {l t D : ℝ} (matrix_linear_exists_lem_1318 : 0 ≤ t) (core_arithmetic_prop_lem_1342 : t ≤ l) :
    ∫ x in (0 : ℝ)..l, (if t ≤ x then D else 0) * Real.exp (-x) =
      D * (Real.exp (-t) - Real.exp (-l)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_exp_le_lem t D 0 t)
    (integrable_exp_le_lem t D t l)]
  have h1 : ∫ x in (0 : ℝ)..t, (if t ≤ x then D else 0) * Real.exp (-x) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le matrix_linear_exists_lem_1318 (f := fun _ => (0 : ℝ))
      continuousOn_const (fun x hx => by
        have hxt : ¬ t ≤ x := not_le.mpr hx.2
        simpa [hxt] using hasDerivAt_const x (0 : ℝ)) (integrable_exp_le_lem t D 0 t)
    simpa using h
  have hd : ∀ x, HasDerivAt (fun x => -D * Real.exp (-x)) (D * Real.exp (-x)) x := by
    intro x
    exact (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (-D)).congr_deriv
      (by ring)
  have h2 : ∫ x in t..l, (if t ≤ x then D else 0) * Real.exp (-x) =
      D * (Real.exp (-t) - Real.exp (-l)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le core_arithmetic_prop_lem_1342
      (f := fun x => -D * Real.exp (-x)) (by fun_prop) (fun x hx => by
        have hxt : t ≤ x := hx.1.le
        simpa [hxt] using hd x) (integrable_exp_le_lem t D t l)
    rw [h]
    ring
  rw [h1, h2, zero_add]

theorem exp_sum_integral_le_lem {l : ℝ} (hl : 0 ≤ l) {K : Finset ℝ} {Δ : ℝ → ℝ} (hK : ∀ t ∈ K, 0 ≤ t ∧ t ≤ l)
    (h0 : ∑ t ∈ K, Δ t = 0) :
    ∫ x in (0 : ℝ)..l, (∑ t ∈ K, if t ≤ x then Δ t else 0) * Real.exp (-x) =
      ∑ t ∈ K, Δ t * Real.exp (-t) := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun t _ => integrable_exp_le_lem t (Δ t) 0 l,
    Finset.sum_congr rfl fun t ht => exp_integral_le_lem_12 (hK t ht).1 (hK t ht).2]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]

end ArtinDedekindLSeries.ConvexMeasureNs2206.ConvexMeasureNs1126

