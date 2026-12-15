import Proofs.AbelianHeights.AbelianHeightsNs16AbelianHeightsNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

open Filter Topology in
theorem abelian_heights_eq_lem_2914 : MatrixLinearNs14 → CoreArithmeticNs180 → LinearRecurrenceNs110 := by
  intro m0 log_sum_prod_exists_lem de hde
  obtain ⟨C, log_sum_prod_exists_lem⟩ := log_sum_prod_exists_lem de (by omega)
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have CoreArithmeticNs646 : (0 : ℝ) < de := by linarith
  refine ⟨max C 1, le_max_right _ _, fun K _ _ f => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, ne, matrix_linear_le_lem_2338⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.arithmeticAction^[n] v ≠ 0 := fun v core_arithmetic_eq_lem_15176 n => by
    induction n with
    | zero => exact core_arithmetic_eq_lem_15176
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ matrix_linear_le_lem_4 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have constantZero : 0 ≤ max C 1 * matrix_linear_le_lem_4 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.arithmeticAction^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * matrix_linear_le_lem_4 f / 2 / 2 ^ n := fun v core_arithmetic_eq_lem_15176 n => by
    have h := (log_sum_prod_exists_lem K f _ (it v core_arithmetic_eq_lem_15176 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.arithmeticAction (f.arithmeticAction^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n = (logHeight (f.arithmeticAction (f.arithmeticAction^[n] v)) - de * logHeight (f.arithmeticAction^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos CoreArithmeticNs646 _), div_div, ← pow_succ']
    exact div_le_div₀ constantZero h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (core_arithmetic_eq_lem_15176 f v)) :=
    fun v core_arithmetic_eq_lem_15176 => (cauchySeq_of_le_geometric_two (step v core_arithmetic_eq_lem_15176)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → core_arithmetic_eq_lem_15176 f (c • v) = core_arithmetic_eq_lem_15176 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.arithmeticAction^[n] (c • v) = c' • f.arithmeticAction^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, matrix_linear_le_lem_2338]⟩
    unfold core_arithmetic_eq_lem_15176
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := ArtinGaloisNs1088.artin_galois_ne_zero_lem_280 h0
    rw [e, scale v c hc]

end MatrixLinearNs184.AbelianHeightsNs16
