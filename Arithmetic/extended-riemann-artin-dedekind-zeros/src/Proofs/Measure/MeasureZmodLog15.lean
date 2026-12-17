module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_sqrt_of_nnreal_lem_2 {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)]
    (ha : e.AuxNs1035 a q) (aux_sym_2090 : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : AuxStruct302 w (Box q)} {R₁ D₁ h_step_25023 z S S₁ h_step_27043 : ℝ} (hr : AuxNs207.AuxStruct74 S S₁ h_step_27043)
    (hqa : ∀ α, Real.log (e.aux_sym_4055 a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : AuxNs243 (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.auxDef_15 (ν v) y) R₁ D₁ h_step_25023) :
    AuxNs243 (e.nnrealDef_8 hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (h_step_25023 + 20 * h_step_27043) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  have h_step_45509 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have h_step_42263 : 1 ≤ S₁ * h_step_27043 := by
    have := hr.fld_1423
    rw [div_le_iff₀ h_step_45509] at this
    linarith
  have aux_sym_6035 : 0 < h_step_27043 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
  have h_step_39859 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_step_45509]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_step_41537 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have h_step_51692 : 1 ≤ sg := Real.one_le_sqrt.mpr h_step_41537
  have h_step_38728 : sg ≤ S₁ := by nlinarith
  have aux_sym_5417 : Real.log (sg / h_step_27043) ≤ 2 * Real.log S₁ := by
    have h1 : sg / h_step_27043 ≤ S₁ * S₁ := by
      rw [div_le_iff₀ aux_sym_6035]
      nlinarith
    calc Real.log (sg / h_step_27043) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) aux_sym_6035) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul h_step_45509.ne' h_step_45509.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / h_step_27043)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have aux_sym_8119 : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.aux_sym_4055 a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.aux_sym_4055 a q α))]
    calc ∑ α, Real.log (e.aux_sym_4055 a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have h_step_1308 : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.aux_sym_4055 a q) → Φ) (X : aux_sym_1797 → Box (e.aux_sym_4055 a q)), AuxNs2909 X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (aux_sym_4249.aux_sym_1256.aux_le_lem_9674 hX.1 fun ω ω' h => by rw [h]).trans
      ((aux_sym_9833.log_card_le_lem_38 hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / h_step_27043)) + 1 with h_step_45057
  have h_step_47832 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := aux_lem_9576 (e.aux_lem_5235 ha wi) h
  have h2 := log_of_nnreal_lem_4 hr 1 hρ (e.aux_sym_9978 a wi) h_step_51692 h_step_38728 (h_step_1308 _) (by linarith) (by linarith) h1
  have h3 := log_of_nnreal_lem_4 hr 1 hρ e.auxDef_439 h_step_51692 h_step_38728 (h_step_1308 _) (by linarith) (by linarith) h2
  have h4 := log_of_nnreal_lem_4 hr 1 hρ e.aux_sym_1769 h_step_51692 h_step_38728 (h_step_1308 _) (by linarith) (by linarith) h3
  have h5 := log_of_nnreal_card_lem_2 hr 1 hρ h_step_51692 h_step_38728 hcard (by linarith) (by linarith) (by linarith) h4
  refine aux_lem_32701 h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end aux_sym_10207.aux_sym_5838.AuxNs5434
