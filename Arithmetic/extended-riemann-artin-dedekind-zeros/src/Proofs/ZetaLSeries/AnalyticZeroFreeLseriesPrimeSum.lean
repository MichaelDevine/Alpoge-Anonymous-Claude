module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace AnalyticZeroFree

open Complex LSeries

noncomputable def lseriesPrimeSumDef (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem lseries_prime_eq_of_sum_lem (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (lseriesPrimeSumDef g) w := by
  have h0 : lseriesPrimeSumDef g 0 = 0 := by simp [lseriesPrimeSumDef, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (lseriesPrimeSumDef g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [lseriesPrimeSumDef, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [lseriesPrimeSumDef, p.2]

theorem log_eq_lem_212 (s : ℕ → ℝ) :
    logMul (lseriesPrimeSumDef fun n => (s n : ℂ)) = lseriesPrimeSumDef fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, lseriesPrimeSumDef]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

theorem zeta_lseries_le_of_prime_norm_lem {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (lseriesPrimeSumDef g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [lseriesPrimeSumDef]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

theorem lseries_prop_of_prime_norm_lem {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (lseriesPrimeSumDef g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (zeta_lseries_le_of_prime_norm_lem hC).trans_lt (by exact_mod_cast hw))

theorem prime_norm_sum_le_lem {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem zeta_lseries_eq_zero_of_prime_lem_2 {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : lseriesPrimeSumDef g n = 0 := by
  unfold lseriesPrimeSumDef
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem lseries_sum_mem_of_prime_lem {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (lseriesPrimeSumDef g) w = ∑ n ∈ S, lseriesPrimeSumDef g n * (n : ℂ) ^ (-w) := by
  have h0 : lseriesPrimeSumDef g 0 = 0 := by simp [lseriesPrimeSumDef, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, zeta_lseries_eq_zero_of_prime_lem_2 hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

theorem lseries_diff_prop_of_prime_lem {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (lseriesPrimeSumDef g)) := by
  have : LSeries (lseriesPrimeSumDef g) = fun w => ∑ n ∈ S, lseriesPrimeSumDef g n * (n : ℂ) ^ (-w) :=
    funext (lseries_sum_mem_of_prime_lem hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : lseriesPrimeSumDef g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [lseriesPrimeSumDef, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end AnalyticZeroFree
