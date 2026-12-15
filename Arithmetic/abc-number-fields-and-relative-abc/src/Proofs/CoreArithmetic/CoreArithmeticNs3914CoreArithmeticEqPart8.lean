import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4
import Proofs.ConvexMeasure.ConvexMeasureNs64LogSumEventuallyPart4
import Proofs.MatrixLinear.ConvexMeasureNs64MatrixLinearLe

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22 injDef_72 matrix_linear_prop_lem_318 convexMeasureDef_222)
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs)

theorem core_arithmetic_eq_lem_7320 : IsLogSumLePred14 := by
  intro _ A d C s _ _ k z R Q hf hz hA h_step_hyp_7150 hQ hk hR diff_on_diff_exists_lem_8 hD
  haveI : ConvexMeasureBoxNs.AbelianHeightsNs314 (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans
      (ConvexMeasureBoxNs.AbelianHeightsNs314.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (ConvexMeasureBoxNs.convex_measure_dvd_of_log_lem h₀ 2) s h_step_hyp_7150
  obtain ⟨_, _, _, anti⟩ := ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 ConvexMeasureBoxNs.convex_measure_lt_lem_288 s h_step_hyp_7150
  obtain ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 ConvexMeasureBoxNs.convex_measure_le_lem_2518 s h_step_hyp_7150
  have hl : 2 ≤ s.lam := ht.trans core_arithmetic_prop_lem_1342
  have PolynomialRingsNs1248 : ((convexMeasureDef_222 z R hf hz).PolynomialRingsNs1248 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (convexMeasureDef_222 z R hf hz).PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, convexMeasureDef_222, injDef_72]
    rw [this, Nat.cast_mul]
    gcongr
  have h_step_hyp_26934 := ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (ConvexMeasureBoxNs.convex_measure_le_of_log_sum_lem hA h₀ 5
      (ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s h_step_hyp_7150
    (convexMeasureDef_222 z R hf hz) (PolynomialRingsNs1248.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (h_step_hyp_26934.core_arithmetic_eq_lem_264 (hdvd k Q hQ hk diff_on_diff_exists_lem_8)).mono
        (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_le_hyp_4776.trans (this.trans p.2.1))
    have hc := ConvexMeasureNs64.inj_eq_lem_146 (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := injDef_72 (M := (A.res p.1).M) hc (fun v => A.primeDef_126 p.1 (z v)) R
      fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 _ (hz v)
    have off : D.MatrixLinearNs2764 ((Q : ℤ), (1 : ℤ)) := matrix_linear_prop_lem_318 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.convex_measure_eq_lem_120 ((Q : ℤ), (1 : ℤ)) = IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) D.z Q := by
      rw [convex_measure_eq_lem_7674 p.1 hc (A.res p.1).mass D (fun v => ConvexMeasureNs64.matrix_linear_eq_lem_3684 _ v), ← D.convex_measure_ne_zero_lem_170 off,
          Int.cast_one]
    have h₂ := sum_le_lem_792 p.1 hc D.z x Q
    have h₃ : s.convexMeasureDef_126 5 ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((convexMeasureDef_222 z R hf hz).H : ℝ) * (convexMeasureDef_222 z R hf hz).PolynomialRingsNs1248 ≤
          s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
