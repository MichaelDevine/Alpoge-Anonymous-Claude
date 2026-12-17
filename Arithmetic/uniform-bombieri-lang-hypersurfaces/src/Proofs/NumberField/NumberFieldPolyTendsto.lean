import Proofs.NumberField.NumberFieldPolyMatrixNeZero5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

open Filter Topology in
theorem aux_sym_9946 : aux_sym_67 → AuxNs358 → aux_sym_7414 := by
  intro m0 aux_sym_1112 de hde
  obtain ⟨C, aux_sym_1112⟩ := aux_sym_1112 de (by omega)
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have aux_sym_1531 : (0 : ℝ) < de := by linarith
  refine ⟨max C 1, le_max_right _ _, fun K _ _ f => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, ne, aux_sym_10448⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.aux_sym_47^[n] v ≠ 0 := fun v aux_sym_6589 n => by
    induction n with
    | zero => exact aux_sym_6589
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ aux_decl_53 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have aux_sym_9577 : 0 ≤ max C 1 * aux_decl_53 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.aux_sym_47^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * aux_decl_53 f / 2 / 2 ^ n := fun v aux_sym_6589 n => by
    have h := (aux_sym_1112 K f _ (it v aux_sym_6589 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.aux_sym_47 (f.aux_sym_47^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n = (logHeight (f.aux_sym_47 (f.aux_sym_47^[n] v)) - de * logHeight (f.aux_sym_47^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos aux_sym_1531 _), div_div, ← pow_succ']
    exact div_le_div₀ aux_sym_9577 h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (aux_sym_6589 f v)) :=
    fun v aux_sym_6589 => (cauchySeq_of_le_geometric_two (step v aux_sym_6589)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → aux_sym_6589 f (c • v) = aux_sym_6589 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.aux_sym_47^[n] (c • v) = c' • f.aux_sym_47^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, aux_sym_10448]⟩
    unfold aux_sym_6589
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
  · obtain ⟨c, hc, e⟩ := aux_sym_3628.aux_lem_11091 h0
    rw [e, scale v c hc]

end AuxNs604.AuxStruct23
