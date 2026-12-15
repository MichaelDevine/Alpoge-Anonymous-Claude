module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs70Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

theorem log_exp_abs_eq_lem {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def IsMatrixLogExpLePred (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem log_exp_abs_prop_lem {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    IsAbsMatrixLePred (IsMatrixLogExpLePred x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [IsMatrixLogExpLePred, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, log_exp_abs_eq_lem hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem matrix_linear_prop_lem_2130 {z : A.M.F} {r : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    CoreArithmeticNs3616 (IsMatrixLogExpLePred x r a N) S (N • 1) (matrixDef_310 z r) (matrixDef_836 x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact convex_measure_iff_of_matrix_lem_2.2 ⟨CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine convex_measure_iff_of_matrix_lem_2.2 ⟨?_, ?_⟩
  · rw [matrixDef_310, ConvexMeasureNs2026.sum_eq_of_has_deriv_lem]
    refine le_iInf fun j => ?_
    rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18]
    erw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (IsMatrixLogExpLePred x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [IsMatrixLogExpLePred]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun y hy => ?_
      rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
      exact (z.step _).1.smul_mem _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 (hS.trans hle) y hy)
    · rw [zero_smul, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
      exact le_top
  · have e : matrixDef_836 x r * IsMatrixLogExpLePred x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [matrixDef_836, IsMatrixLogExpLePred, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ coeff_ne_zero_of_val_lem
        simp only [IsMatrixLogExpLePred, Matrix.of_apply]
        rw [ite_eq_right fun h => coeff_ne_zero_of_val_lem (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem tendsto_log_exp_eventually_lem (hl : σ.ConvexMeasureNs70 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.ConvexMeasureNs70 fun J => 2 * r J + 1 :=
  (((hl.sum_mem_lem_8 c).sum_mem_lem_8 2).add (ConvexMeasureNs1342.tendsto_abs_eventually_lem_8 σ)).mono fun J => by
    have := hr J
    omega

theorem exp_eventually_of_tendsto_log_lem (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (matrixDef_836 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at matrix_eq_zero_lem_168
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [log_exp_abs_eq_lem (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (matrix_eq_zero_lem_168.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

structure MatrixLinearNs2918 (σ : ConvexMeasureNs1342) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  polynomial_rings_eq_lem_5214 : σ.ConvexMeasureNs70 lam
  fin : ∀ J, A.ConvexMeasureReductionNs2 (z J)
  int : ∀ J, ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace MatrixLinearNs2918
variable (h : MatrixLinearNs2918 σ lam c z r x ξ)
def tensorLiouvilleDef : ConvexMeasureNs644 A σ :=
  ⟨fun J => 2 * r J + 1, fun J => matrixDef_310 (z J) (r J), fun J => matrixDef_836 (x J) (r J),
    fun J => convex_measure_ne_zero_lem_138 (h.fin J) _, tendsto_log_exp_eventually_lem h.polynomial_rings_eq_lem_5214 h.range, exp_eventually_of_tendsto_log_lem h.range h.one_le h.lim⟩

theorem matrix_linear_le_lem_626 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.ConvexMeasureNs104 (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvpolyPolyDef_12 (ξ * b) (core_arithmetic_prop_lem_12 S hS) ≤ h.tensorLiouvilleDef := by
  rw [convex_measure_iff_lem_348]
  refine ⟨fun J => IsMatrixLogExpLePred (x J) (r J) (b * lam J) (IsExpLePred34 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => matrix_linear_prop_lem_2130 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.tendsto_eq_lem_376).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 hu k i
  refine (log_exp_abs_prop_lem (h.one_le J) _ _ (log_abs_le_lem_204 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (log_abs_le_lem_88 hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right matrix_eq_zero_lem_168 hu
  rw [e] at key
  linarith

theorem matrix_linear_le_lem_1046 : mvpolyPolyDef_12 (ξ * -c) o ≤ h.tensorLiouvilleDef :=
  h.matrix_linear_le_lem_626 (-c) (fun _ => convex_measure_eq_lem_3958) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem tendsto_log_abs_le_lem : h.tensorLiouvilleDef.ConvexMeasureFamilyNs := ⟨ξ * c, by rw [← mul_neg]; exact h.matrix_linear_le_lem_1046⟩

theorem log_card_le_of_matrix_lem_8 {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).integrable_integral_eq_of_tendsto_lem * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U h.tensorLiouvilleDef) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.log_abs_le_lem_44
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * coreArithmeticDef_2634 (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, coreArithmeticDef_2634]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((tendsto_log_exp_eventually_lem h.polynomial_rings_eq_lem_5214 h.range).tendsto_abs_eventually_lem (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.tendsto_log_abs_le_lem.U R).2.2) lim ?_
  filter_upwards [σ.tendsto_log_eventually_lem_2] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end MatrixLinearNs2918

end ConvexMeasureNs644
end PlacedTensorLiouville
