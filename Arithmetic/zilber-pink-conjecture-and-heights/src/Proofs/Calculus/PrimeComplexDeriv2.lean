module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace aux_sym_9833

open Complex LSeries

noncomputable def primeComplexDef_8 (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem complex_sum_eq_lem_3 (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (primeComplexDef_8 g) w := by
  have h0 : primeComplexDef_8 g 0 = 0 := by simp [primeComplexDef_8, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (primeComplexDef_8 g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [primeComplexDef_8, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [primeComplexDef_8, p.2]

theorem complex_log_eq_lem_5 (s : ℕ → ℝ) :
    logMul (primeComplexDef_8 fun n => (s n : ℂ)) = primeComplexDef_8 fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, primeComplexDef_8]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

theorem le_of_prime_complex_lem {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (primeComplexDef_8 g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [primeComplexDef_8]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

theorem of_prime_complex_lem_2 {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (primeComplexDef_8 g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (le_of_prime_complex_lem hC).trans_lt (by exact_mod_cast hw))

theorem prime_norm_le_of_complex_lem {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem eq_zero_of_prime_complex_lem {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : primeComplexDef_8 g n = 0 := by
  unfold primeComplexDef_8
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem complex_sum_eq_of_prime_lem_2 {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (primeComplexDef_8 g) w = ∑ n ∈ S, primeComplexDef_8 g n * (n : ℂ) ^ (-w) := by
  have h0 : primeComplexDef_8 g 0 = 0 := by simp [primeComplexDef_8, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, eq_zero_of_prime_complex_lem hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

theorem complex_deriv_of_prime_lem_2 {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (primeComplexDef_8 g)) := by
  have : LSeries (primeComplexDef_8 g) = fun w => ∑ n ∈ S, primeComplexDef_8 g n * (n : ℂ) ^ (-w) :=
    funext (complex_sum_eq_of_prime_lem_2 hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : primeComplexDef_8 g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [primeComplexDef_8, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end aux_sym_9833
