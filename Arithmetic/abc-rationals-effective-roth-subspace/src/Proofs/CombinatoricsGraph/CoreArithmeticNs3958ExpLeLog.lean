import Proofs.CoreArithmetic.CoreArithmeticNs3958ComplexAnalyticStruct8
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticEq
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticEqPart2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private lemma exp_le_of_log_lem_2 {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def IsExpSumEqPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (π : ℝ),
    IsConvexMeasureLePred44 Z z π → ComplexAnalyticStruct8 S Z (π + ∑ α, 2 * Real.exp (n * S.val_fld_5290 - z α)) 0

theorem combinatorics_graph_eq_lem_984 : IsExpSumEqPred2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_13192, h_has_deriv_hyp_6, -⟩ := core_arithmetic_eq_lem_20226
  intro A d n S σ _ _ Z z π IsConvexMeasureExistsPred82
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := h_has_deriv_hyp_6 _ Z _ IsConvexMeasureExistsPred82.1 (h_step_hyp_13192 Z z π IsConvexMeasureExistsPred82 _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact exp_le_of_log_lem_2 P.2.pos n (S.log_le_fld_32 P hP).2

def IsExpAbsNeZeroPred4 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    ComplexAnalyticStruct8 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        ComplexAnalyticStruct8 S (convexMeasureDef_582 Z α γ β χ) p (m + 2 * T)

theorem combinatorics_graph_eq_lem_5838 : IsExpAbsNeZeroPred4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_16870, -⟩ := core_arithmetic_eq_lem_20226
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -, -, -, -, h_step_hyp_15994, -⟩ := core_arithmetic_eq_lem_12288
  intro A d n S σ _ _ Z p m α γ β χ T IsConvexMeasureExistsPred82 hαγ hβ hT
  refine h_step_hyp_34918 S _ _ _ _ (hAnd S _ _ _ _ IsConvexMeasureExistsPred82 (h_step_hyp_15994 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_step_hyp_16870 _ Z E p α γ β χ hE hαγ hu⟩

def IsMatrixSurjSumEqPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → convexMeasureDef_228) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    ComplexAnalyticStruct8 S Z p m →
        S.CoreArithmeticNs3990 m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    ComplexAnalyticStruct8 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem combinatorics_graph_eq_lem_5602 : IsMatrixSurjSumEqPred2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_46282, -⟩ := core_arithmetic_eq_lem_20226
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -⟩ := core_arithmetic_eq_lem_12288
  intro A d n S σ _ _ τ _ _ Z p m m' M IsConvexMeasureExistsPred82 hM
  refine h_step_hyp_34918 S _ _ _ _ (hAnd S _ _ _ _ IsConvexMeasureExistsPred82 hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, h_step_hyp_46282 _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma exp_sum_le_of_log_card_lem {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (matrix_eq_zero_lem_168 : 20 ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_log_le_hyp_1168 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have h_abs_hyp_36 (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos h_lt_hyp_1466 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (h_log_le_hyp_1168.trans diff_on_diff_exists_lem_8) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => h_abs_hyp_36 α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one h_lt_hyp_1466).2 (by linarith))

def IsCardLePred114 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (π : ℝ),
    CardStruct30 S b J t → LogStruct44 n b C S.schemesCurvesDef_788 J t → IsConvexMeasureLePred44 Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    ComplexAnalyticStruct8 S Z (π + J⁻¹) 0

theorem combinatorics_graph_eq_lem_2330 : IsCardLePred114 := by
  intro A d n S σ _ _ b C J t Z z π hS val_fld_6034 IsConvexMeasureExistsPred82 hz hcard
  have hsum := exp_sum_le_of_log_card_lem val_fld_6034.prop_fld_718 val_fld_6034.log_le_lem_222 val_fld_6034.prop_fld_2310.2.1 hz hcard
  rw [← hS.val_fld_5290] at hsum
  obtain ⟨B, hB, hE⟩ := combinatorics_graph_eq_lem_984 S Z z π IsConvexMeasureExistsPred82
  refine ⟨B, hB, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP h_le_hyp_15198
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end ExplicitBounds.CoreArithmeticNs3958
