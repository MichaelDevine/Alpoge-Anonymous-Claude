module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureExp13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs4988

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem aux_le_lem_4538 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  classical
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : ¬ X ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    push_neg at hlt
    rw [pow_succ]
    linarith

theorem aux_sym_288 : ∀ c' : ℕ, ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → aux_sym_2427} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50), 1 ≤ x → AuxNs3481 ce c c' B x h_step_41925 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, aux_sym_10207.Frame c' sc (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η)) Θ z N (aux_sym_9581 h η P) (fun α => 2 ^ e α) Ω := by
  intro c'
  refine ⟨0, fun ce _ => ⟨c', ?_⟩⟩
  intro B x h_step_41925 Θ sc h η M z σ _ P m N e hh hη aux_sym_600 hx hs hm hP hcard he hN hN'
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      have h1 := sc.ω.aux_sym_7409
      rw [aux_sym_8036, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P₀ hP₀
    exact h7.trans (sc.aux_sym_7862 P₀ hP₀).2
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_8188 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le h_step_33655]
    have := Real.exp_one_lt_d9
    linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hs.aux_sym_4392.fld_2143
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_32202 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  have h_step_36435 : Real.log (h * sc.T) = Real.log h + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have hch : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := hs.log_fld_44
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_step_55190 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_le_lem_4538 (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ c')
  have aux_sym_5406 : ∀ α, sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e α := by
    intro α
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [(he α).1]
  have htwo : 2 * sc.T ^ c' ≤ sc.Y ^ (3 * sc.n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have h_step_33441 : ∀ α, k ≤ e α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((aux_sym_969.trans htwo).trans (aux_sym_5406 α))
  have hsplit : ∀ α, ((2 ^ e α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (e α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (h_step_33441 α)]
  have hβ : (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η)).β = h := by
    simp [aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68]
  refine ⟨fun α => 2 ^ (e α - k), hcard, hN, hN', fun α => (aux_sym_10207.aux_sym_5838.AuxNs5409.aux_ne_zero_lem_597 (P α) (hP α) hh hη aux_sym_600).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · beta_reduce
    rw [hβ]
    have hq : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ sc.Y ^ (3 * sc.n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    push_cast
    exact hq.trans (aux_sym_5406 α)
  · beta_reduce
    push_cast
    rw [Real.log_pow]
    exact (he α).2
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right aux_sym_6640 (by positivity)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right aux_sym_969 (by positivity)

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs4988
