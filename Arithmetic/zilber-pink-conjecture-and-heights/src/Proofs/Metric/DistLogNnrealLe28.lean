module

public import Proofs.Metric.ZmodDistLog13
public import Proofs.Metric.DistLogNnrealLe24
public import Proofs.Measure.MeasureZmodLog28
public import Proofs.Measure.MeasureLogFinsetEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem dist_le_lem_302 (w : AuxNs1686) {T aux_sym_1872 lo : ℝ} (hT : 100 ≤ T) (aux_sym_4053 : 100 ≤ aux_sym_1872) (hlo : 1 ≤ lo)
    (h_step_22815 : lo ≤ aux_sym_1872) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.AuxNs1526 x' ∧ AuxNs2652 x' (auxDef_4286 aux_sym_1872 T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.auxDef_6224 P x') (lo.toNNReal • aux_sym_9505 (w.A.res P) Z) ≤ 3) ∧
      aux_sym_2804 x' ^ 2 ≤ 10 * aux_sym_1872 ^ 2 * T := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_47210 : H Z ≤ T ^ 2 := by nlinarith
  have h_step_8625 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_35126 : Real.log lo ≤ aux_sym_1872 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have aux_sym_5417 : Real.log (T * lo) ≤ T + aux_sym_1872 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ aux_sym_1872 * 20 * T * (1 + T + aux_sym_1872) := by
      have h_step_17229 : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ aux_sym_1872 * 20 * T * (1 + Real.log (T * lo)) := by
            apply mul_le_mul_of_nonneg_right _ h_step_17229
            nlinarith
        _ ≤ aux_sym_1872 * 20 * T * (1 + T + aux_sym_1872) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : aux_sym_1872 * 20 * T * (1 + T + aux_sym_1872) + 3 ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have a1 : 20 * aux_sym_1872 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right aux_sym_4053 (by positivity : (0:ℝ) ≤ aux_sym_1872 * T ^ 2)
        nlinarith [this]
      have a2 : 20 * aux_sym_1872 ^ 2 * T ≤ aux_sym_1872 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ aux_sym_1872 ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * aux_sym_1872 * T + 3 ≤ aux_sym_1872 ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ aux_sym_1872 * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ aux_sym_1872 * T)
        nlinarith [this]
      nlinarith
    have h3 : aux_sym_1872 ^ 2 * T ^ 2 ≤ (auxDef_4286 aux_sym_1872 T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := dist_le_of_log_lem_2 w.aux_sym_8186 aux_sym_5944 aux_sym_9572 h_step_47210 hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ^ 2 = H Z := aux_eq_lem_12804 aux_sym_5944
  have h_step_1937 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ≤ 2 * √T := by
    have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : aux_sym_2804 y ≤ 3 + lo * (2 * √T) := by
    have h1 : aux_sym_2804 y ≤ dist y (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 Z) + aux_sym_2804 (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 Z) :=
      dist_triangle _ _ _
    rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left h_step_1937 (by linarith)
    linarith
  have hy0 : 0 ≤ aux_sym_2804 y := dist_nonneg
  have h_step_53037 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ aux_sym_1872 * (2 * √T) := mul_le_mul_of_nonneg_right h_step_22815 (by positivity)
  have hsq : (3 + aux_sym_1872 * (2 * √T)) ^ 2 ≤ 10 * aux_sym_1872 ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - aux_sym_1872 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end aux_sym_9833
