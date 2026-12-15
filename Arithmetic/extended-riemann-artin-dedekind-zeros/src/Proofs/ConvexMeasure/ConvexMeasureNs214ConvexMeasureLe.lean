module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs214

open MeasureTheory

theorem convex_measure_le_lem_2494 {η β a Δ : ℝ} (hη : 0 < η) (h_le_hyp_5230 : η ≤ β) (h_le_hyp_4492 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_hyp_1598 : ∀ k, 0 ≤ ψ k)
    (h_step_hyp_59594 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (u : ℝ) (hu1 : a + β ≤ u) (hu2 : u ≤ a + Δ - β - η) :
    (1 - β) * sumDef_600 η β ψ ≤ expSumDef_4 η β a Δ ψ u := by
  have h_ne_zero_hyp_1696 : 0 < β := lt_of_lt_of_le hη h_le_hyp_5230
  have hu0 : 0 ≤ u := by linarith
  set m := ⌊u / η⌋₊ with hm
  have hm1 : (m : ℝ) * η ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hη.le)
    rw [← hm] at h
    calc (m : ℝ) * η ≤ u / η * η := mul_le_mul_of_nonneg_right h hη.le
      _ = u := div_mul_cancel₀ u hη.ne'
  have matrix_linear_eq_zero_lem_508 : u < ((m : ℝ) + 1) * η := by
    have h := Nat.lt_floor_add_one (u / η)
    rw [← hm] at h
    calc u = u / η * η := (div_mul_cancel₀ u hη.ne').symm
      _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right h hη
  set K := (Finset.range (⌊β / η⌋₊ + 1)).filter (fun k => ψ k ≠ 0) with hK
  have h_le_hyp_4358 : ∀ k ∈ K, ((k : ℝ) + 1) * η ≤ β := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    by_contra h
    exact hk' (h_step_hyp_59594 k (lt_of_not_ge h))
  have artin_galois_eq_lem_8704 : ∀ k ∈ K, k < m := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * η < ((m : ℝ) + 1) * η := by linarith [h_le_hyp_4358 k hk]
    have h2 := lt_of_mul_lt_mul_right h1 hη.le
    have h3 : (k : ℝ) < m := by linarith
    exact_mod_cast h3
  have hcast : ∀ k ∈ K, ((m - k : ℕ) : ℝ) = m - k := fun k hk => Nat.cast_sub (artin_galois_eq_lem_8704 k hk).le
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k ∈ K, (k : ℝ) * η ≤ u - ((m - k : ℕ) : ℝ) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    linarith
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k ∈ K, u - ((m - k : ℕ) : ℝ) * η < ((k : ℝ) + 1) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    have : ((m : ℝ) + 1) * η = m * η + η := by ring
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith
  have hcol : ∀ k ∈ K, coreArithmeticDef_2130 η ψ (m - k) u = ψ k := by
    intro k hk
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
    unfold coreArithmeticDef_2130
    rw [if_pos (by linarith [polynomial_rings_le_of_mvpoly_poly_lem_152 k hk])]
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [polynomial_rings_le_of_mvpoly_poly_lem_152 k hk]) hη.le), le_div_iff₀ hη,
      div_lt_iff₀ hη]
    exact ⟨polynomial_rings_le_of_mvpoly_poly_lem_152 k hk, mvpoly_poly_ideal_exists_lem_42 k hk⟩
  have hmem : ∀ k ∈ K, m - k ∈ IsConvexMeasureLePred52 η β a Δ := by
    intro k hk
    have h_lt_hyp_964 : ((m - k : ℕ) : ℝ) * η ≤ u := by
      have := polynomial_rings_le_of_mvpoly_poly_lem_152 k hk
      have : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
      linarith
    unfold IsConvexMeasureLePred52
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, by linarith⟩
    · have h1 : m ≤ ⌊(a + Δ) / η⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      have h2 := Nat.floor_le_ceil ((a + Δ) / η)
      omega
    · linarith [mvpoly_poly_ideal_exists_lem_42 k hk, h_le_hyp_4358 k hk]
  have hinj : Set.InjOn (fun k => m - k) (K : Set ℕ) := by
    intro linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272 linear_recurrence_eq_lem_500 core_arithmetic_eq_lem_1694 h
    have := artin_galois_eq_lem_8704 linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272
    have := artin_galois_eq_lem_8704 linear_recurrence_eq_lem_500 core_arithmetic_eq_lem_1694
    simp only at h
    omega
  have hsub : K.image (fun k => m - k) ⊆ IsConvexMeasureLePred52 η β a Δ := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hmem k hk
  have sum_le_lem_332 : ∀ s ∈ IsConvexMeasureLePred52 η β a Δ, s ∉ K.image (fun k => m - k) →
      0 ≤ Real.exp ((s : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ s u := by
    intro s _ _
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold coreArithmeticDef_2130
    split_ifs
    · exact h_ne_zero_hyp_1598 _
    · exact le_rfl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub sum_le_lem_332
  rw [Finset.sum_image hinj] at hsum
  have h_step_hyp_24042 : sumDef_600 η β ψ = ∑ k ∈ K, ψ k := by
    rw [sumDef_600, hK, Finset.sum_filter_ne_zero]
  unfold expSumDef_4
  calc (1 - β) * sumDef_600 η β ψ = ∑ k ∈ K, (1 - β) * ψ k := by rw [h_step_hyp_24042, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, Real.exp (-(u / 2)) *
          (Real.exp (((m - k : ℕ) : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ (m - k) u) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcol k hk, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (h_ne_zero_hyp_1598 k)
        have h1 := Real.add_one_le_exp (-(u / 2) + ((m - k : ℕ) : ℝ) * η / 2)
        have h2 := mvpoly_poly_ideal_exists_lem_42 k hk
        have h3 := h_le_hyp_4358 k hk
        linarith
    _ = Real.exp (-(u / 2)) * ∑ k ∈ K,
          Real.exp (((m - k : ℕ) : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ (m - k) u := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(u / 2)) * ∑ s ∈ IsConvexMeasureLePred52 η β a Δ,
          Real.exp ((s : ℝ) * η / 2) * coreArithmeticDef_2130 η ψ s u :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs214
