module
public import Proofs.Measure.MeasureIntegralExpLt
public import Proofs.Measure.MeasurableMeasureContinuousIff
public import Proofs.Measure.MeasureIntegrableIntegral116

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs5281

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem aux_le_lem_3518 (hh : 0 < h₀) : (auxDef_1837 (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold auxDef_1837
  linarith

theorem aux_mem_lem_1602 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : logDef_107 e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold logDef_107
  split_ifs
  · exact aux_mem_lem_1682 he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem exp_iff_lem_13 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (aux_sym_3898 : j₂ + auxDef_1837 (1 / 20) h₀ < j₃ - auxDef_1837 (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - auxDef_1837 (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + auxDef_1837 (1 / 20) h₀ ∧
      j₃ - auxDef_1837 (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + auxDef_1837 (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * logDef_107 e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have h_step_269 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := aux_iff_lem_1605 (F := finsetSumDef_141 e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - auxDef_1837 (1 / 20) h₀) (b := j₂ + auxDef_1837 (1 / 20) h₀)
    (c := j₃ - auxDef_1837 (1 / 20) h₀) (hi := j₃ + auxDef_1837 (1 / 20) h₀) aux_sym_3898 (by omega)
    (fun t ht => aux_eq_zero_lem_1594 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => aux_eq_zero_lem_1594 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t aux_sym_799 aux_sym_4050 => aux_eq_lem_5409 he (by norm_num) (by norm_num) hh h_step_269 (Set.mem_Ico.2 ⟨aux_sym_799, aux_sym_4050⟩))
    (aux_lem_2172 he (by norm_num) (by norm_num) hh j₂ j₃)
    (aux_lem_31394 he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [logDef_107, if_pos hμ, ← exp_log_iff_lem hβ' hh hμ p, ← exp_log_iff_lem_7 hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem aux_sym_275 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < logDef_107 e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : logDef_107 e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have h_step_269 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [logDef_107, if_pos hμ] at h0 h1
  rw [← exp_log_iff_lem hβ' hh hμ, ← exp_log_iff_lem_7 hβ' hh hμ, ← exp_log_iff_lem hβ' hh hμ,
    ← exp_log_iff_lem_7 hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - auxDef_1837 (1 / 20) h₀ ∨ j₃ + auxDef_1837 (1 / 20) h₀ ≤ t
  · exfalso
    have := aux_eq_zero_lem_1594 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + auxDef_1837 (1 / 20) h₀ ≤ t ∧ t < j₃ - auxDef_1837 (1 / 20) h₀
    · exfalso
      have := aux_eq_lem_5409 he (by norm_num) (by norm_num) hh h_step_269 (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem exp_lt_lem_20 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < logDef_107 e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [logDef_107, if_pos hμ] at h0
  rw [← exp_log_iff_lem_7 hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := aux_eq_zero_lem_1594 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem aux_sym_2346 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    logDef_107 e (1 / 20) h₀ β' 0 j₂ μ = 1 - logDef_107 e (1 / 20) h₀ β' j₂ j₃ μ := by
  have h_step_269 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← exp_log_iff_lem hβ' hh hμ] at hlo
  rw [← exp_log_iff_lem_7 hβ' hh hμ] at hhi
  rw [logDef_107, logDef_107, if_pos hμ, if_pos hμ]
  have aux_sym_1264 := aux_eq_lem_11729 (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [aux_eq_lem_5409 he (by norm_num) (by norm_num) hh h_step_269 (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at aux_sym_1264
  linarith

theorem eq_zero_of_exp_lem_3 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + auxDef_1837 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    logDef_107 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← exp_log_iff_lem hβ' hh hμ] at hhi
  rw [logDef_107, if_pos hμ]
  exact aux_eq_zero_lem_1594 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem eq_zero_of_exp_lem_6 (he : AuxNs1583 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(auxDef_1837 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    logDef_107 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold logDef_107
  split_ifs with hμ
  · rw [← exp_log_iff_lem_7 hβ' hh hμ] at hlo
    exact aux_eq_zero_lem_1594 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end AuxNs5281
end aux_sym_9833
