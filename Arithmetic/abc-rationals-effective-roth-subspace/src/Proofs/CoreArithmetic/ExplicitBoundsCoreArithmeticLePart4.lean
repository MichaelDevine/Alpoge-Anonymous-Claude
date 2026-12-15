import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44

noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

def IsCoreArithmeticLePred334 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n),
  ((IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ ackermannBound W.scale W.logDef_68 ∧
  ackermannBound W.scale W.logDef_68 ≤ MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.scale) W.logDef_68 ∧
  MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.scale) W.logDef_68 ≤ (1 + 3 / W.logDef_78 ^ 2) * ackermannBound W.scale W.logDef_68 ∧
  MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.scale) W.logDef_68 ≤
    2 / 5 * ((IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℕ) : ℝ) ^ 2

private theorem core_arithmetic_le_lem_4876 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem core_arithmetic_le_lem_2946 : IsCoreArithmeticLePred334 := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.logDef_78 := by
    have := W.abs_le_lem_2164.prop_fld_2310.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.val_fld_1092 ≠ 0 := by have := W.abs_le_lem_2164.prop_fld_910; omega
  set t := W.logDef_78
  set L := t ^ W.val_fld_1092
  set η := IsConvexMeasureLePred W.scale
  set lam := ((IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have val_fld_4128 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := abs_sum_le_lem_138 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    val_fld_4128 (by linarith) (by linarith)
  have hmem := combinatorics_graph_le_lem_624 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    val_fld_4128 (by linarith) (by linarith)
  have hX := MatrixLinearNs1650.CoreArithmeticWindowsNs.sum_le_lem_578 (Λ := W.logDef_68) val_fld_4128 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |ackermannBound W.scale W.logDef_68 - _| ≤ _ at hs
  change ackermannBound W.scale W.logDef_68 ≤ _ ∧ _ ≤ (1 + η) ^ 2 * ackermannBound W.scale W.logDef_68 at hX
  set K := ackermannBound W.scale W.logDef_68
  set X := MatrixLinearNs1650.sumDef_208 η W.logDef_68
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have h_log_le_hyp_68 : L ≤ lam := convex_measure_le_lem_3932
  have h_log_lt_hyp_44 : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have h_step_hyp_50598 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have h_le_hyp_3562 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_hyp_3562 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_4876 val_fld_4128.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end ExplicitBounds
