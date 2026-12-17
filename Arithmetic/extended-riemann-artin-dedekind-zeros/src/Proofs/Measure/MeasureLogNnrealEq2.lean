module
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
import Proofs.Measure.MeasureDistExpLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs6573

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem eq_of_nnreal_lem_211 (w : aux_sym_9833.AuxNs1686) {Γ Γ' : Type} (V : aux_sym_1797 → Γ) (V' : aux_sym_1797 → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (h_step_47210 : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (aux_sym_6910 : (lam : ℝ) ≤ G ^ 3) :
    lam • aux_sym_9505 w.A.toAuxStruct53 V ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 V' = lam • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 V V') ∧
      w.aux_sym_49 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := aux_sym_9780 (W := w.A.toAuxStruct53) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, aux_sym_7451]
  · have aux_sym_4786 : (0 : ℝ) < T := by linarith
    have h_step_24143 : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have h_step_17508 : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_step_24143 aux_sym_4786.le
    have h_step_25107 : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have h_step_41509 : 0 < G := by
      have := pow_pos aux_sym_4786 30; linarith
    have aux_sym_4074 : s ^ 2 = G := Real.sq_sqrt h_step_41509.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := h_step_17508.trans h_step_25107
    have h_step_41943 : 2 * T ≤ G := by nlinarith
    have hL : Loc (aux_sym_352 V V') := Loc.aux_sym_352 hV hV'
    have hHp : H (aux_sym_352 V V') ≤ (2  * T) ^ 2 := by
      have := aux_le_lem_268 hV hV'; nlinarith
    have aux_sym_6035 : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := dist_log_le_lem_12  w.aux_sym_8186 hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) aux_sym_6035 hδ1 hHp
    have aux_sym_5417 : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right h_step_41943 (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← aux_sym_4074, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have aux_sym_9572 : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left aux_sym_5417 1) aux_sym_9572
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have aux_sym_4939 : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ aux_sym_4939 (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end aux_sym_10207.AuxNs124.AuxNs6573
