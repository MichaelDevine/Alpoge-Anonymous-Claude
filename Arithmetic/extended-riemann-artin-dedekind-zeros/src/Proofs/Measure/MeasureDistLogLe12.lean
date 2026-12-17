module

public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureDistNnreal8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem dist_log_le_of_sqrt_lem {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : AuxStruct302 w (Box q)} {R D o z S S₁ h_step_27043 : ℝ}
    (hr : AuxNs207.AuxStruct74 S S₁ h_step_27043) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : AuxNs243 y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * h_step_27043) + 4 ≤ R')
    (X₀ : aux_sym_1797 → Box q) (h_step_36059 : AuxNs2909 X₀) :
    ∃ (aux_sym_9820 : Fin k → w.A.M.F) (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R'), (∀ v, w.A.AuxNs1526 (aux_sym_9820 v)) ∧
      (∀ v, w.d.D (aux_sym_9820 v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (aux_sym_9820 v) (t • (e.auxDef_15 (ν v) y).Y X₀) ≤ t * (o + 3 * h_step_27043) + 4) ∧
      ∀ pt : ℤ × ℤ, auxDef_4804 ν pt →
        AuxNs243 (aux_sym_5632 hν pt t R' fun v => e.auxDef_15 (ν v) y) (R' / t + o + 3 * h_step_27043 + 5 / t)
          (w.d.D ((auxDef_7061 hν aux_sym_9820 R' hz).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * h_step_27043 + 10 / t) := by
  obtain ⟨aux_sym_9820, hzI, hfin, h_step_21322, hdist, h_step_25907⟩ := dist_le_of_nnreal_lem_11 hk hν ht (R₀ := R')
    (z := fun v => e.auxDef_15 (ν v) y) (fun v => log_sqrt_lem_7 e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ h_step_36059
  refine ⟨aux_sym_9820, hzI, hfin, h_step_21322, hdist, fun pt aux_sym_2202 => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * h_step_27043 + 5 / t = R' / t + (o + 3 * h_step_27043) + 5 / t := by ring
  rw [e1]
  exact h_step_25907 pt aux_sym_2202

end aux_sym_10207.aux_sym_5838.AuxNs5434
