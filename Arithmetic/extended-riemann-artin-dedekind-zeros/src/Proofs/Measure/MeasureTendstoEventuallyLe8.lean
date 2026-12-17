module

public import Mathlib

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

theorem eventually_filter_le_of_tendsto_lem {G : ℝ → ℝ} {c C δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hG : Tendsto G atTop (𝓝 c))
    (aux_sym_5024 : ∀ᶠ t in atTop, ∃ t' ≥ t + h, G t' - G t ≤ C * rexp (-δ * t)) :
    ∃ C' : ℝ, ∀ᶠ t in atTop, c - G t ≤ C' * rexp (-δ * t) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 aux_sym_5024
  choose! next h_step_35513 h_step_29426 using hT₀
  set q := rexp (-δ * h) with hq
  have aux_sym_2439 : 0 ≤ q := (Real.exp_pos _).le
  have aux_sym_1386 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; nlinarith
  set M := max C 0 with hM
  have aux_sym_7333 : 0 ≤ M := le_max_right _ _
  refine ⟨M / (1 - q), ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t ht
  set seq : ℕ → ℝ := fun k => next^[k] t with hseq
  have h_step_1961 : ∀ k, seq (k + 1) = next (seq k) := fun k => by
    simp only [hseq, Function.iterate_succ_apply']
  have h_step_27865 : ∀ k : ℕ, t + k * h ≤ seq k := by
    intro k
    induction k with
    | zero => simp [hseq]
    | succ k ih =>
      have hT : T₀ ≤ seq k := by
        have : (0 : ℝ) ≤ k * h := mul_nonneg k.cast_nonneg hh.le
        linarith
      rw [h_step_1961]
      have := h_step_35513 (seq k) hT
      push_cast
      linarith
  have h_step_44614 : ∀ k, T₀ ≤ seq k := fun k => by
    have : (0 : ℝ) ≤ k * h := mul_nonneg k.cast_nonneg hh.le
    linarith [h_step_27865 k]
  have h_step_51964 : ∀ k : ℕ, G (seq (k + 1)) - G (seq k) ≤ M * rexp (-δ * t) * q ^ k := by
    intro k
    rw [h_step_1961]
    refine (h_step_29426 (seq k) (h_step_44614 k)).trans ?_
    have h1 : rexp (-δ * seq k) ≤ rexp (-δ * t) * q ^ k := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [h_step_27865 k]
    calc C * rexp (-δ * seq k) ≤ M * rexp (-δ * seq k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ M * (rexp (-δ * t) * q ^ k) := mul_le_mul_of_nonneg_left h1 aux_sym_7333
      _ = M * rexp (-δ * t) * q ^ k := by ring
  have hsum : ∀ k : ℕ, G (seq k) - G t ≤ M / (1 - q) * rexp (-δ * t) := by
    intro k
    have h_step_24092 : G (seq k) - G t = ∑ j ∈ Finset.range k, (G (seq (j + 1)) - G (seq j)) := by
      rw [Finset.sum_range_sub (fun j => G (seq j))]
      simp [hseq]
    have h_step_39632 : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one aux_sym_2439 aux_sym_1386]
      exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg aux_sym_2439 j)
        (summable_geometric_of_lt_one aux_sym_2439 aux_sym_1386)
    have hE : 0 ≤ M * rexp (-δ * t) := mul_nonneg aux_sym_7333 (Real.exp_pos _).le
    calc G (seq k) - G t ≤ ∑ j ∈ Finset.range k, M * rexp (-δ * t) * q ^ j := by
          rw [h_step_24092]; exact Finset.sum_le_sum fun j _ => h_step_51964 j
      _ = M * rexp (-δ * t) * ∑ j ∈ Finset.range k, q ^ j := by rw [Finset.mul_sum]
      _ ≤ M * rexp (-δ * t) * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left h_step_39632 hE
      _ = M / (1 - q) * rexp (-δ * t) := by ring
  have htend : Tendsto seq atTop atTop := by
    refine tendsto_atTop_mono h_step_27865 ?_
    exact tendsto_atTop_add_const_left _ t
      (Tendsto.atTop_mul_const hh tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k => G (seq k) - G t) atTop (𝓝 (c - G t)) :=
    (hG.comp htend).sub_const _
  exact le_of_tendsto' hlim hsum

end aux_sym_9833
