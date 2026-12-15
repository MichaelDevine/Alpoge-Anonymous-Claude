import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceNs796

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs1024

variable {n : ℕ}

def sumDef_54 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 Bool n κ x y * b y

def coreArithmeticDef_712 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem core_arithmetic_eq_lem_23166 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    sumDef_54 κ (a + a') b = sumDef_54 κ a b + sumDef_54 κ a' b := by
  simp only [sumDef_54, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_11342 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    sumDef_54 κ a (b + b') = sumDef_54 κ a b + sumDef_54 κ a b' := by
  simp only [sumDef_54, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_17416 (κ : ℝ) (q r : Bool × Fin n) :
    sumDef_54 κ (coreArithmeticDef_712 q) (coreArithmeticDef_712 r) = matrixMatrixDef_4 Bool n κ q r := by
  simp only [sumDef_54, coreArithmeticDef_712, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem core_arithmetic_lt_lem_650 (h : 0 < n) : wittSubspaceDef_758 (⟨0, h⟩ : Fin n) = coreArithmeticDef_712 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [wittSubspaceDef_758, coreArithmeticDef_712, Fin.ext_iff]

theorem core_arithmetic_eq_lem_21320 {k : ℕ} (h : k + 1 < n) :
    wittSubspaceDef_758 (⟨k + 1, h⟩ : Fin n) = coreArithmeticDef_712 (false, ⟨k + 1, h⟩) + coreArithmeticDef_712 (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [wittSubspaceDef_758, coreArithmeticDef_712, Fin.ext_iff]

theorem core_arithmetic_eq_lem_3108 (h : 0 < n) :
    matrixDef_204 (⟨0, h⟩ : Fin n) = coreArithmeticDef_712 (false, ⟨0, h⟩) + coreArithmeticDef_712 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [matrixDef_204, coreArithmeticDef_712, Fin.ext_iff]

theorem core_arithmetic_eq_lem_20264 {k : ℕ} (h : k + 1 < n) :
    matrixDef_204 (⟨k + 1, h⟩ : Fin n) = (coreArithmeticDef_712 (false, ⟨k + 1, h⟩) + coreArithmeticDef_712 (true, ⟨k + 1, h⟩)) +
      (coreArithmeticDef_712 (false, ⟨k, by omega⟩) + coreArithmeticDef_712 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [matrixDef_204, coreArithmeticDef_712, Fin.ext_iff]

end CoreArithmeticNs1024

open CoreArithmeticNs1024 in
theorem core_arithmetic_eq_lem_4684 : CoreArithmeticNs1024 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j IsConvexMeasureExistsPred82 hw
  have key : ∀ a b, tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) = sumDef_54 κ a b := fun a b => hξ.gram Z w a b IsConvexMeasureExistsPred82 hw
  rw [← convex_measure_eq_zero_lem_266, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [core_arithmetic_lt_lem_650 hj, core_arithmetic_eq_lem_3108 hj]
    simp only [core_arithmetic_eq_lem_23166, core_arithmetic_eq_lem_11342, core_arithmetic_eq_lem_17416]
    simp [matrixMatrixDef_4]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [core_arithmetic_eq_lem_21320 hj, core_arithmetic_eq_lem_20264 hj]
    simp only [core_arithmetic_eq_lem_23166, core_arithmetic_eq_lem_11342, core_arithmetic_eq_lem_17416]
    simp [matrixMatrixDef_4]
    exact ⟨by ring, by ring, by ring⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
