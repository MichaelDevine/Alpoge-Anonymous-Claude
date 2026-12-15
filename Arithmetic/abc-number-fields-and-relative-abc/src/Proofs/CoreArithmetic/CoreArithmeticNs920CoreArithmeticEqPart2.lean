import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs920
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma core_arithmetic_eq_lem_8810 (κ : ℝ) (x y : σ × Fin n) : matrixMatrixDef_4 σ n κ x y = matrixMatrixDef_4 σ n κ y x := by
  unfold matrixMatrixDef_4
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma witt_subspace_eq_lem_1806 (S : ConvexMeasureNs412 d n) (a b : σ × Fin n → ℝ) : polynomialRingsDef_1168 S a b = polynomialRingsDef_1168 S b a := by
  unfold polynomialRingsDef_1168
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [core_arithmetic_eq_lem_8810]; ring

lemma witt_subspace_eq_lem_2118 (S : ConvexMeasureNs412 d n) (a b : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S (fun x => a x - b x) (fun x => a x - b x) = polynomialRingsDef_1168 S a a + polynomialRingsDef_1168 S b b - 2 * polynomialRingsDef_1168 S a b := by
  have h : polynomialRingsDef_1168 S (fun x => a x - b x) (fun x => a x - b x) =
      polynomialRingsDef_1168 S a a - polynomialRingsDef_1168 S a b - polynomialRingsDef_1168 S b a + polynomialRingsDef_1168 S b b := by
    simp only [polynomialRingsDef_1168, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, witt_subspace_eq_lem_1806 S b a]; ring

lemma convex_measure_eq_zero_lem_266 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : X) : CoreArithmeticNs3666.tensorLiouvilleDef_126 x x = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x ^ 2 := by
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [dist_self]; ring

theorem core_arithmetic_eq_lem_2994 : IsPrimeZmodMemPred4 := by
  intro A d n S σ _ _ P E a b hP hU
  have IsConvexMeasureExistsPred82 := S.convex_measure_prop_lem_1608 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.ζ P E u) (S.ζ P E v) = polynomialRingsDef_1168 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => IsConvexMeasureExistsPred82.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ P E u) ^ 2 = polynomialRingsDef_1168 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, convex_measure_eq_zero_lem_266]
  have hs := witt_subspace_eq_lem_2118 S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = polynomialRingsDef_1168 S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold tac_step_4; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold tac_step_4
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem; exact dist_nonneg)]

lemma row (S : ConvexMeasureNs412 d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma artin_galois_le_of_val_lem (S : ConvexMeasureNs412 d n) (c : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.prop_fld_2326
  have step : polynomialRingsDef_1168 S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold polynomialRingsDef_1168
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold matrixMatrixDef_4
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_step_hyp_3412 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_step_hyp_3412 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_step_hyp_3412 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem core_arithmetic_eq_lem_22730 : IsAbsSumLePred36 := by
  intro A d n S σ _ _ a b
  have key := artin_galois_le_of_val_lem S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.prop_fld_2326; positivity
  unfold tac_step_4
  by_cases h0 : 0 ≤ polynomialRingsDef_1168 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem core_arithmetic_eq_lem_8966 : IsCoreArithmeticEqPred984 := fun _ _ => core_arithmetic_eq_lem_2994
theorem core_arithmetic_eq_lem_12888 : IsCoreArithmeticEqPred1864 := fun _ _ => core_arithmetic_eq_lem_22730

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs920
