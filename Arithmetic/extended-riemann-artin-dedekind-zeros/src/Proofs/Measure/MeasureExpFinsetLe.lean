module

public import Proofs.Measure.MeasureIntegralComplex21

@[expose] public section

namespace aux_sym_10207.AuxNs1330.AuxNs911

open MeasureTheory

theorem aux_le_lem_6240 {η β a Δ : ℝ} (hη : 0 < η) (h_step_18742 : η ≤ β) (h_step_16345 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_step_43690 : ∀ k, 0 ≤ ψ k)
    (h_step_52740 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (u : ℝ) (hu1 : a + β ≤ u) (hu2 : u ≤ a + Δ - β - η) :
    (1 - β) * finsetSumDef_143 η β ψ ≤ expSumDef_5 η β a Δ ψ u := by
  have h_step_45916 : 0 < β := lt_of_lt_of_le hη h_step_18742
  have hu0 : 0 ≤ u := by linarith
  set m := ⌊u / η⌋₊ with hm
  have hm1 : (m : ℝ) * η ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hη.le)
    rw [← hm] at h
    calc (m : ℝ) * η ≤ u / η * η := mul_le_mul_of_nonneg_right h hη.le
      _ = u := div_mul_cancel₀ u hη.ne'
  have aux_sym_3668 : u < ((m : ℝ) + 1) * η := by
    have h := Nat.lt_floor_add_one (u / η)
    rw [← hm] at h
    calc u = u / η * η := (div_mul_cancel₀ u hη.ne').symm
      _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right h hη
  set K := (Finset.range (⌊β / η⌋₊ + 1)).filter (fun k => ψ k ≠ 0) with hK
  have h_step_15953 : ∀ k ∈ K, ((k : ℝ) + 1) * η ≤ β := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    by_contra h
    exact hk' (h_step_52740 k (lt_of_not_ge h))
  have aux_sym_9143 : ∀ k ∈ K, k < m := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * η < ((m : ℝ) + 1) * η := by linarith [h_step_15953 k hk]
    have h2 := lt_of_mul_lt_mul_right h1 hη.le
    have h3 : (k : ℝ) < m := by linarith
    exact_mod_cast h3
  have hcast : ∀ k ∈ K, ((m - k : ℕ) : ℝ) = m - k := fun k hk => Nat.cast_sub (aux_sym_9143 k hk).le
  have aux_sym_8976 : ∀ k ∈ K, (k : ℝ) * η ≤ u - ((m - k : ℕ) : ℝ) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    linarith
  have aux_sym_10764 : ∀ k ∈ K, u - ((m - k : ℕ) : ℝ) * η < ((k : ℝ) + 1) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    have : ((m : ℝ) + 1) * η = m * η + η := by ring
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith
  have hcol : ∀ k ∈ K, aux_sym_7892 η ψ (m - k) u = ψ k := by
    intro k hk
    have aux_sym_6142 : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
    unfold aux_sym_7892
    rw [if_pos (by linarith [aux_sym_8976 k hk])]
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [aux_sym_8976 k hk]) hη.le), le_div_iff₀ hη,
      div_lt_iff₀ hη]
    exact ⟨aux_sym_8976 k hk, aux_sym_10764 k hk⟩
  have hmem : ∀ k ∈ K, m - k ∈ finsetDef_172 η β a Δ := by
    intro k hk
    have h_step_24146 : ((m - k : ℕ) : ℝ) * η ≤ u := by
      have := aux_sym_8976 k hk
      have : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
      linarith
    unfold finsetDef_172
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, by linarith⟩
    · have h1 : m ≤ ⌊(a + Δ) / η⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      have h2 := Nat.floor_le_ceil ((a + Δ) / η)
      omega
    · linarith [aux_sym_10764 k hk, h_step_15953 k hk]
  have hinj : Set.InjOn (fun k => m - k) (K : Set ℕ) := by
    intro aux_sym_5336 aux_sym_6640 aux_sym_5555 aux_sym_969 h
    have := aux_sym_9143 aux_sym_5336 aux_sym_6640
    have := aux_sym_9143 aux_sym_5555 aux_sym_969
    simp only at h
    omega
  have hsub : K.image (fun k => m - k) ⊆ finsetDef_172 η β a Δ := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hmem k hk
  have aux_sym_2555 : ∀ s ∈ finsetDef_172 η β a Δ, s ∉ K.image (fun k => m - k) →
      0 ≤ Real.exp ((s : ℝ) * η / 2) * aux_sym_7892 η ψ s u := by
    intro s _ _
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold aux_sym_7892
    split_ifs
    · exact h_step_43690 _
    · exact le_rfl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub aux_sym_2555
  rw [Finset.sum_image hinj] at hsum
  have h_step_21305 : finsetSumDef_143 η β ψ = ∑ k ∈ K, ψ k := by
    rw [finsetSumDef_143, hK, Finset.sum_filter_ne_zero]
  unfold expSumDef_5
  calc (1 - β) * finsetSumDef_143 η β ψ = ∑ k ∈ K, (1 - β) * ψ k := by rw [h_step_21305, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, Real.exp (-(u / 2)) *
          (Real.exp (((m - k : ℕ) : ℝ) * η / 2) * aux_sym_7892 η ψ (m - k) u) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcol k hk, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (h_step_43690 k)
        have h1 := Real.add_one_le_exp (-(u / 2) + ((m - k : ℕ) : ℝ) * η / 2)
        have h2 := aux_sym_10764 k hk
        have h3 := h_step_15953 k hk
        linarith
    _ = Real.exp (-(u / 2)) * ∑ k ∈ K,
          Real.exp (((m - k : ℕ) : ℝ) * η / 2) * aux_sym_7892 η ψ (m - k) u := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(u / 2)) * ∑ s ∈ finsetDef_172 η β a Δ,
          Real.exp ((s : ℝ) * η / 2) * aux_sym_7892 η ψ s u :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end aux_sym_10207.AuxNs1330.AuxNs911
