import Proofs.CoreArithmetic.LCoreArithmetic1290
import Proofs.MatrixLinear.MatrixLinearNs2792LinearRecurrenceNat

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
open Matrix Finset
section
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H X Y h P : 𝔸}

def IsSubmoduleIffPred56 (H : 𝔸) : Submodule ℂ 𝔸 := LinearMap.ker (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H + LinearMap.id)
theorem matrix_linear_iff_lem_398 : X ∈ IsSubmoduleIffPred56 H ↔ H * X - X * H = -X := add_eq_zero_iff_eq_neg
theorem matrix_linear_eq_zero_lem_410 (c : H * H * H = H) {U V W : 𝔸} (a : U ∈ IsSubmoduleIffPred56 H) (b : V ∈ IsSubmoduleIffPred56 H) (d : W ∈ IsSubmoduleIffPred56 H) : U * V * W = 0 := by
  have k : ∀ U ∈ IsSubmoduleIffPred56 H, ∀ V ∈ IsSubmoduleIffPred56 H, U * V * H = U * V := fun U a V b => by
    have e := matrix_linear_iff_lem_398.1 b
    have linear_recurrence_eq_lem_486 := (sum_le_lem_4 c (matrix_linear_iff_lem_398.1 a)).1
    have linear_recurrence_eq_lem_500 := (sum_le_lem_4 c e).1
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      U * linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_486 * V + (2 : ℂ)⁻¹ • (U * H * e + U * e * (H - 1) - U * e)
  linear_combination (norm := noncomm_ring) U * k V b W d - k U a V b * W + U * V * matrix_linear_iff_lem_398.1 d
theorem matrix_linear_exists_lem_80 (c : Commute X Y) : Commute (matrixLinearDef_1088 X) Y := ((Commute.one_left _).add_left c).add_left ((c.pow_left 2).smul_left _)

theorem artin_galois_le_lem_812 (hh : X * Y - Y * X = h) (hY : h * Y - Y * h = -(Y + Y)) (MatrixLinearNs2232 : X * P = 0) (CoreArithmeticStruct98 : P * Y = 0) (hP : h * P = P * h)
    (PP : P * P = P) (ComplexAnalyticNs164 : Y * Y * Y = 0) : ∃ p q : 𝔸, (p * p = p ∧ p * P = p) ∧ (q * q = q ∧ q * P = q) ∧ p + q = P * h ∧
      ∀ (t : ℂ) m, Commute m Y → P * (m * (matrixLinearDef_1088 (-(t • X)) * matrixLinearDef_1088 (t • Y))) * P =
        P * m * P * (1 - t ^ 2 • p) * P * (1 - t ^ 2 • q) * P := by
  have s1 : X * (Y * P) = P * h := by linear_combination (norm := noncomm_ring) hh * P + Y * MatrixLinearNs2232 + hP
  have s2 : X * (Y * (Y * P)) = Y * (P * h) + Y * (P * h) - Y * P - Y * P := by
    linear_combination (norm := noncomm_ring) hh * Y * P + hY * P + Y * s1 + Y * hP
  have witt_subspace_eq_lem_2272 : Y * Y * P * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) = 0 := by
    linear_combination (norm := noncomm_ring) X * ComplexAnalyticNs164 * P - hh * Y * Y * P - (hY * Y + Y * hY) * P - Y * Y * hP - Y * s2
  have matrix_linear_le_lem_238 : P * (h * (h * h)) = (3 : ℂ) • (P * (h * h)) - (2 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (6 : ℂ)⁻¹ •
      (X * X * witt_subspace_eq_lem_2272 - X * s2 * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) - s1 * (h + h - 1 - 1) * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1))
  have matrix_linear_le_lem_1950 : P * (h * (h * (h * h))) = (7 : ℂ) • (P * (h * h)) - (6 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) matrix_linear_le_lem_238 * h + (3 : ℂ) • matrix_linear_le_lem_238
  have r1 : ∀ z, h * (P * z) = P * (h * z) := fun z => by rw [← mul_assoc, hP, mul_assoc]
  have r2 : ∀ z, P * (P * z) = P * z := fun z => by rw [← mul_assoc, PP]
  have x1 : ∀ z, X * (P * z) = 0 := fun z => by rw [← mul_assoc, MatrixLinearNs2232, zero_mul]
  have core_arithmetic_le_lem_5742 : ∀ z, X * (Y * (P * z)) = P * (h * z) := fun z => by rw [← mul_assoc Y, ← mul_assoc, s1, mul_assoc]
  refine ⟨(2 : ℂ)⁻¹ • ((3 : ℂ) • (P * h) - P * (h * h)), (2 : ℂ)⁻¹ • (P * (h * h) - P * h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by module,
    fun t m c => ?_⟩
  any_goals simp only [matrixLinearDef_1088, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, hP, PP, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950]
  · module
  · module
  · have core_arithmetic_le_lem_1694 : ∀ z, P * (m * (Y * z)) = 0 := fun z => by rw [← mul_assoc m, c.eq, mul_assoc, ← mul_assoc, CoreArithmeticStruct98, zero_mul]
    simp only [matrixLinearDef_1088, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, MatrixLinearNs2232, s1, s2, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_1694]
    module
end

variable {κ d ι : Type} [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
theorem det_eq_of_matrix_lem_68 {p : Matrix κ κ ℂ} (h : p * p = p) (τ : ℂ) : (1 - τ • p).det = (1 - τ) ^ p.rank := by
  let b := Module.finBasis ℂ (LinearMap.range (toLin' p))
  obtain ⟨B, C, e1, e2⟩ : ∃ (B : Matrix κ (Fin p.rank) ℂ) (C : Matrix (Fin p.rank) κ ℂ), B * C = p ∧ C * B = 1 :=
    ⟨LinearMap.toMatrix b (Pi.basisFun ℂ κ) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℂ κ) b (toLin' p).rangeRestrict,
      (LinearMap.toMatrix_comp _ b _ _ _).symm.trans (by
        rw [LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' p),
      (LinearMap.toMatrix_comp b _ b _ _).symm.trans ((congrArg _ (LinearMap.ext (by
        rintro ⟨_, x, rfl⟩
        exact Subtype.ext (show p *ᵥ p *ᵥ x = p *ᵥ x by rw [mulVec_mulVec, h])))).trans (LinearMap.toMatrix_id b))⟩
  generalize p.rank = k at B C e1 e2
  rw [← e1, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, e2,
    show (1 : Matrix (Fin k) (Fin k) ℂ) - τ • 1 = (1 - τ) • 1 by rw [sub_smul, one_smul], det_smul, det_one, mul_one,
    Fintype.card_fin]

theorem sum_mem_of_matrix_lem_32 {H : Matrix κ κ ℂ} {X Y h : ι → Matrix κ κ ℂ} {B : Matrix κ d ℂ} {C : Matrix d κ ℂ} (c : H * H * H = H)
    (e1 : B * C = coreArithmeticDef_2384 H) (e2 : C * B = 1) (hX : ∀ a, X a ∈ IsSubmoduleIffPred56 H) (hY : ∀ a, Y a ∈ IsSubmoduleIffPred56 (-H))
    (hh : ∀ a, X a * Y a - Y a * X a = h a ∧ h a * Y a - Y a * h a = -(Y a + Y a))
    (cm : ∀ a b, a ≠ b → Commute (X a) (X b) ∧ Commute (Y a) (Y b) ∧ Commute (X a) (Y b)) :
    ∃ k : ι → ℕ, (∀ a, (coreArithmeticDef_2384 H * h a).trace = k a) ∧ ∀ (t : ι → ℂ) (s : Finset ι),
      (C * (matrixLinearDef_1088 (-∑ a ∈ s, t a • X a) * matrixLinearDef_1088 (∑ a ∈ s, t a • Y a)) * B).det = ∏ a ∈ s, (1 - t a ^ 2) ^ k a := by
  classical
  have c' : -H * -H * -H = -H := by linear_combination (norm := noncomm_ring) -c
  have IsCoreArithmeticLtPred24 : ∀ Z : Matrix d κ ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have core_arithmetic_eq_lem_4388 : ∀ Z : Matrix d d ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  choose p q p1 witt_subspace_eq_lem_336 polynomialRingsDef_1072 z using fun a => artin_galois_le_lem_812 (P := coreArithmeticDef_2384 H) (hh a).1 (hh a).2 (sum_le_lem_4 c (matrix_linear_iff_lem_398.1 (hX a))).1 (by
      linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (sum_le_lem_4 c' (matrix_linear_iff_lem_398.1 (hY a))).2.1) (by
      have k : Commute (h a) H := by
        rw [← (hh a).1]
        show _ * _ = _ * _
        linear_combination (norm := noncomm_ring) X a * matrix_linear_iff_lem_398.1 (hY a) - matrix_linear_iff_lem_398.1 (hX a) * Y a - matrix_linear_iff_lem_398.1 (hY a) * X a + Y a * matrix_linear_iff_lem_398.1 (hX a)
      exact (((k.mul_right k).sub_right k).smul_right _).eq) (by rw [← e1, Matrix.mul_assoc, IsCoreArithmeticLtPred24])
    (matrix_linear_eq_zero_lem_410 c' (hY a) (hY a) (hY a))
  have dt : ∀ (p : Matrix κ κ ℂ) (τ : ℂ), p * p = p ∧ p * coreArithmeticDef_2384 H = p → (C * ((1 - τ • p) * B)).det = (1 - τ) ^ p.rank :=
    fun p τ k => by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, e2, det_one_sub_mul_comm, Matrix.mul_assoc, e1, smul_mul_assoc, k.2,
        det_eq_of_matrix_lem_68 k.1]
  refine ⟨fun a => (p a).rank + (q a).rank, fun a => by
    rw [← polynomialRingsDef_1072, trace_add, MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_of_matrix_lem_750 (p1 a).1, MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_of_matrix_lem_750 (witt_subspace_eq_lem_336 a).1, Nat.cast_add], fun t s => ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [matrixLinearDef_1088, e2]
  | insert a s ha ih =>
    have n : ∀ b ∈ s, b ≠ a := fun b m => ne_of_mem_of_not_mem m ha
    have m1 := neg_mem (sum_mem fun b (_ : b ∈ s) => (IsSubmoduleIffPred56 H).smul_mem (t b) (hX b))
    have log_sum_prod_exists_lem := neg_mem ((IsSubmoduleIffPred56 H).smul_mem (t a) (hX a))
    have abelian_heights_eq_lem_2914 := sum_mem fun b (_ : b ∈ s) => (IsSubmoduleIffPred56 (-H)).smul_mem (t b) (hY b)
    have val_fld_1812 := (IsSubmoduleIffPred56 (-H)).smul_mem (t a) (hY a)
    have linear_recurrence_eq_lem_486 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).1.smul_left (t b)
    have linear_recurrence_eq_lem_500 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.1.smul_left (t b)
    have linear_recurrence_eq_lem_320 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.2.smul_left (t b)
    have linear_recurrence_eq_lem_844 := Commute.sum_left s _ _ fun b m => (cm a b (n b m).symm).2.2.symm.smul_left (t b)
    have := congrArg (fun M => (C * M * B).det) (z a (t a) _ ((matrix_linear_exists_lem_80 linear_recurrence_eq_lem_320.neg_left).mul_left (matrix_linear_exists_lem_80 linear_recurrence_eq_lem_500)))
    rw [sum_insert ha, sum_insert ha, prod_insert ha, add_comm (t a • X a), add_comm (t a • Y a), neg_add,
      core_arithmetic_eq_lem_11994 (linear_recurrence_eq_lem_486.smul_right _).neg_left.neg_right.eq (matrix_linear_eq_zero_lem_410 c m1 log_sum_prod_exists_lem log_sum_prod_exists_lem) (matrix_linear_eq_zero_lem_410 c m1 m1 log_sum_prod_exists_lem),
      core_arithmetic_eq_lem_11994 (linear_recurrence_eq_lem_500.smul_right _).eq (matrix_linear_eq_zero_lem_410 c' abelian_heights_eq_lem_2914 val_fld_1812 val_fld_1812) (matrix_linear_eq_zero_lem_410 c' abelian_heights_eq_lem_2914 abelian_heights_eq_lem_2914 val_fld_1812),
      (matrix_linear_exists_lem_80 (matrix_linear_exists_lem_80 (linear_recurrence_eq_lem_844.smul_right (t a)).neg_right).symm).mul_mul_mul_comm, ← ih, pow_add, ← dt _ _ (p1 a), ← dt _ _ (witt_subspace_eq_lem_336 a),
      mul_comm, ← det_mul, ← det_mul]
    simpa only [← e1, Matrix.mul_assoc, IsCoreArithmeticLtPred24, core_arithmetic_eq_lem_4388, e2, Matrix.mul_one] using this

end PureShimura.L
