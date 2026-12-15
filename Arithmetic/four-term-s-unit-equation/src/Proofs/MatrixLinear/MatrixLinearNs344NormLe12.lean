module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
public import Proofs.MatrixLinear.MatrixLinearNs344LinearRecurrence
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem norm_le_lem_12 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure MatrixLinearNs1560 (M : ConvexMeasureNs826.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  val_fld_3274 : ConvexMeasureNs836 x₀ R
  convex_measure_eq_lem_2568 : ConvexMeasureNs836 x' R
  val_fld_1504 : ConvexMeasureNs836 x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace MatrixLinearNs1560
variable (T : MatrixLinearNs1560 M)

def convexMeasureDef_14 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem matrix_det_ne_zero_lem_48 (v : Fin 3) : (convexMeasureDef_14 K v).det ≠ 0 := by fin_cases v <;> simp [convexMeasureDef_14, Matrix.det_fin_two]

theorem matrix_linear_ne_lem_32 : Pairwise fun v w => convexMeasureDef_14 K v 0 0 * convexMeasureDef_14 K w 0 1 ≠ convexMeasureDef_14 K v 0 1 * convexMeasureDef_14 K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [convexMeasureDef_14]

theorem matrix_linear_eq_lem_10122 (v : Fin 3) : ConvexMeasureNs836 (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.val_fld_3274, T.convex_measure_eq_lem_2568, T.val_fld_1504]

def matrixLinearDef_14 : Data2 M 3 := ⟨convexMeasureDef_14 K, matrix_det_ne_zero_lem_48, matrix_linear_ne_lem_32, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.matrix_linear_eq_lem_10122⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem mono_eq_lem_126 : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem mono_eq_lem_22 : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem matrix_linear_le_lem_2180 : T.matrixLinearDef_14.PolynomialRingsNs1248 = 3 * T.R := by simp [Data2.PolynomialRingsNs1248, matrixLinearDef_14]

theorem matrix_linear_eq_lem_13550 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem matrix_linear_eq_zero_lem_998 : T.x₀.integrable_integral_eq_of_tendsto_lem + T.x'.integrable_integral_eq_of_tendsto_lem = 0 := by
  have h₀ := T.val_fld_3274.integral_eq_lem_234
  have h' := T.convex_measure_eq_lem_2568.integral_eq_lem_234
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), matrixLinearDef_900 (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), matrixLinearDef_900 (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.mass_2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.mass_2) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← convex_measure_eq_lem_6674, h.sup_eq_top, h.inf_eq_bot, convex_measure_eq_zero_lem_754, add_zero, ConvexMeasureNs826.mass_2]
  linarith

theorem matrix_linear_eq_lem_6196 (e : ℕ) (y : Fin e → M.W) (i : Fin e) : arithmeticAction M.W (matrixDef_736 (convexMeasureDef_14 K 1) e) y i = y i.rev := by
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [matrixDef_736, matrixMatrixDef_274, convexMeasureDef_14, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [matrixDef_736, matrixMatrixDef_274, convexMeasureDef_14, coeff_X_pow, this]

theorem matrix_linear_eq_lem_7482 (e : ℕ) : sumDef_528 K e * matrixDef_736 (convexMeasureDef_14 K 2) e = 1 := by
  ext j k
  have bas : CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem (convexMeasureDef_14 K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem, matrixMatrixDef_274, convexMeasureDef_14, sub_eq_add_neg]
  have h := CoreArithmeticNs112.coeff_eq_of_deg_sum_lem_2 (taylor (1 : K)) (CoreArithmeticNs112.matrix_det_deg_exists_lem (convexMeasureDef_14 K 2) k.2) j
  have h_step_hyp_45078 : taylor (1 : K) (CoreArithmeticNs112.matrix_linear_eq_of_mvpoly_poly_lem (convexMeasureDef_14 K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [h_step_hyp_45078, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem matrix_linear_exists_lem_886 (e : ℕ) : T.matrixLinearDef_14.polynomialRingsDef_1168 e ≤ CoreArithmeticStepNs2 T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ linearRecurrenceDef ((T.matrixLinearDef_14.z v).step (T.R - j))) ∧
      arithmeticAction M.W (matrixDef_736 (convexMeasureDef_14 K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (sum_eq_of_has_deriv_lem fun j : Fin e =>
      (T.matrixLinearDef_14.z v).step (T.matrixLinearDef_14.R v - j)).map (matrixDef_736 (T.matrixLinearDef_14.g v) e)) v hf
    exact ⟨y, (matrix_linear_iff_lem_502 _ _).1 hy, h⟩
  refine ⟨(matrix_linear_iff_lem_502 _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show convexMeasureDef_14 K 0 = 1 from rfl, matrix_det_coeff_ne_zero_lem, core_arithmetic_eq_lem_248]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [matrix_linear_eq_lem_6196, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [CoreArithmeticNs170.Sub.matrix_iff_lem_148, SetLike.mem_coe, Submodule.mem_comap, core_arithmetic_eq_lem_6568, matrix_linear_eq_lem_7482, core_arithmetic_eq_lem_248]
    refine (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def suppSumDef (s d : ℕ) : ℝ := matrixLinearDef_900 (T.P (T.R - s)) - matrixLinearDef_900 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem matrix_linear_le_lem_1636 (s d : ℕ) : 0 ≤ T.suppSumDef s d := sub_nonneg.2 (core_arithmetic_le_lem_1328 (matrix_linear_le_lem_1492 _ _))

def CoreArithmeticNs2824 (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, matrixLinearDef_900 (T.x₁.step ((3 * T.R : ℕ) - j)) - matrixLinearDef_900 (T.matrixLinearDef_14.polynomialRingsDef_1168 e)

theorem matrix_linear_le_lem_800 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.CoreArithmeticNs2824 e := by
  have := core_arithmetic_le_lem_1328 (T.matrix_linear_exists_lem_886 e)
  rw [matrix_linear_mem_lem_1422 fun i hi => T.matrix_linear_eq_lem_13550 he hi, convex_measure_eq_zero_lem_754] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => matrix_le_lem_220 _))

theorem sum_le_lem_712 (t : ℕ) : ∑ s ∈ Finset.range t, T.suppSumDef s (t - s) ≤ T.CoreArithmeticNs2824 (2 * T.R + t) := by
  have h := (core_arithmetic_le_lem_1328 (T.matrix_linear_exists_lem_886 (2 * T.R + t))).trans
    (sum_le_lem_1098 T.mono_eq_lem_126 T.mono_eq_lem_22 (fun i hi => T.matrix_linear_eq_lem_13550 le_rfl hi) t T.R)
  simp only [suppSumDef, Finset.sum_sub_distrib, CoreArithmeticNs2824, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => matrix_le_lem_220 _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem sum_mem_lem_1782 {z : M.F} {ρ : ℕ} (hz : ConvexMeasureNs836 z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), matrixLinearDef_900 (z.step (ρ - j)) =
      (norm_integral_eq_of_measurable_lem z ^ 2 + (2 * ρ + 1) * z.integrable_integral_eq_of_tendsto_lem + ρ * (ρ + 1) * M.mass_2) / 2 := by
  let D : Data2 M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.PolynomialRingsNs1248 = ρ := by simp [Data2.PolynomialRingsNs1248, D]
  have h := D.sum_mem_lem_1246 hp
  simp only [D.sum_mem_lem_2044 hp, convex_measure_eq_lem_6014 D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem sum_mem_lem_86 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.CoreArithmeticNs2824 (e + 1) = (norm_integral_eq_of_measurable_lem T.x₁ ^ 2 - norm_integral_eq_of_measurable_lem (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 q) ^ 2) / 2 := by
  have h := T.matrixLinearDef_14.sum_mem_lem_1246 hq
  have hm : ∑ v, (T.matrixLinearDef_14.z v).integrable_integral_eq_of_tendsto_lem = T.x₁.integrable_integral_eq_of_tendsto_lem := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.integrable_integral_eq_of_tendsto_lem) T.matrix_linear_eq_zero_lem_998).trans (zero_add _)
  rw [T.matrix_linear_le_lem_2180, hm] at h
  simp only [CoreArithmeticNs2824, Finset.sum_sub_distrib]
  rw [h, sum_mem_lem_1782 (T.val_fld_1504.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem matrix_linear_exists_lem_944 {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.suppSumDef (s₀ + a) (u + 1) ≤ (norm_integral_eq_of_measurable_lem T.x₁ ^ 2 - norm_integral_eq_of_measurable_lem (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 q) ^ 2) / 2 := by
  refine norm_le_lem_12 T.matrix_linear_le_lem_1636 hW hT ?_
  rw [← T.sum_mem_lem_86 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.matrix_linear_le_lem_800 (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_le_lem_712 (t + 1)

end MatrixLinearNs1560
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
