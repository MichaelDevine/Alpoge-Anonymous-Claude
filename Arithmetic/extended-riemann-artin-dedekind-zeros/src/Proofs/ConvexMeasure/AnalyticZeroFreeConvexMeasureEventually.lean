module

public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

theorem convex_measure_eventually_of_tendsto_lem {G : ℝ → ℝ} {c C δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hG : Tendsto G atTop (𝓝 c))
    (core_arithmetic_exists_lem_630 : ∀ᶠ t in atTop, ∃ t' ≥ t + h, G t' - G t ≤ C * rexp (-δ * t)) :
    ∃ C' : ℝ, ∀ᶠ t in atTop, c - G t ≤ C' * rexp (-δ * t) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 core_arithmetic_exists_lem_630
  choose! next h_step_hyp_40226 h_step_hyp_33418 using hT₀
  set q := rexp (-δ * h) with hq
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := (Real.exp_pos _).le
  have polynomial_rings_eq_lem_774 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; nlinarith
  set M := max C 0 with hM
  have prop_fld_1538 : 0 ≤ M := le_max_right _ _
  refine ⟨M / (1 - q), ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t ht
  set seq : ℕ → ℝ := fun k => next^[k] t with hseq
  have h_step_hyp_2288 : ∀ k, seq (k + 1) = next (seq k) := fun k => by
    simp only [hseq, Function.iterate_succ_apply']
  have h_step_hyp_31598 : ∀ k : ℕ, t + k * h ≤ seq k := by
    intro k
    induction k with
    | zero => simp [hseq]
    | succ k ih =>
      have hT : T₀ ≤ seq k := by
        have : (0 : ℝ) ≤ k * h := mul_nonneg k.cast_nonneg hh.le
        linarith
      rw [h_step_hyp_2288]
      have := h_step_hyp_40226 (seq k) hT
      push_cast
      linarith
  have h_le_hyp_12430 : ∀ k, T₀ ≤ seq k := fun k => by
    have : (0 : ℝ) ≤ k * h := mul_nonneg k.cast_nonneg hh.le
    linarith [h_step_hyp_31598 k]
  have h_step_hyp_58698 : ∀ k : ℕ, G (seq (k + 1)) - G (seq k) ≤ M * rexp (-δ * t) * q ^ k := by
    intro k
    rw [h_step_hyp_2288]
    refine (h_step_hyp_33418 (seq k) (h_le_hyp_12430 k)).trans ?_
    have h1 : rexp (-δ * seq k) ≤ rexp (-δ * t) * q ^ k := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [h_step_hyp_31598 k]
    calc C * rexp (-δ * seq k) ≤ M * rexp (-δ * seq k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ M * (rexp (-δ * t) * q ^ k) := mul_le_mul_of_nonneg_left h1 prop_fld_1538
      _ = M * rexp (-δ * t) * q ^ k := by ring
  have hsum : ∀ k : ℕ, G (seq k) - G t ≤ M / (1 - q) * rexp (-δ * t) := by
    intro k
    have h_finrank_sum_mem_hyp : G (seq k) - G t = ∑ j ∈ Finset.range k, (G (seq (j + 1)) - G (seq j)) := by
      rw [Finset.sum_range_sub (fun j => G (seq j))]
      simp [hseq]
    have h_eq_hyp_6910 : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774]
      exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg polynomial_rings_eq_lem_1442 j)
        (summable_geometric_of_lt_one polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774)
    have hE : 0 ≤ M * rexp (-δ * t) := mul_nonneg prop_fld_1538 (Real.exp_pos _).le
    calc G (seq k) - G t ≤ ∑ j ∈ Finset.range k, M * rexp (-δ * t) * q ^ j := by
          rw [h_finrank_sum_mem_hyp]; exact Finset.sum_le_sum fun j _ => h_step_hyp_58698 j
      _ = M * rexp (-δ * t) * ∑ j ∈ Finset.range k, q ^ j := by rw [Finset.mul_sum]
      _ ≤ M * rexp (-δ * t) * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left h_eq_hyp_6910 hE
      _ = M / (1 - q) * rexp (-δ * t) := by ring
  have htend : Tendsto seq atTop atTop := by
    refine tendsto_atTop_mono h_step_hyp_31598 ?_
    exact tendsto_atTop_add_const_left _ t
      (Tendsto.atTop_mul_const hh tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k => G (seq k) - G t) atTop (𝓝 (c - G t)) :=
    (hG.comp htend).sub_const _
  exact le_of_tendsto' hlim hsum

end AnalyticZeroFree
