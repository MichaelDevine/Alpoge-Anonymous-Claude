import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def coreArithmeticDef_1290 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def coreArithmeticDef_2384 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def CoreArithmeticNs2718 (H v : 𝔸) : Prop := coreArithmeticDef_1290 H * v * (1 - coreArithmeticDef_1290 H) = 0 ∧ (1 - coreArithmeticDef_2384 H) * v * coreArithmeticDef_2384 H = 0

theorem core_arithmetic_eq_lem_3972 (h : H * H * H = H) : H * coreArithmeticDef_2384 H = -coreArithmeticDef_2384 H := by
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem core_arithmetic_eq_lem_1734 (h : H * H * H = H) : H * coreArithmeticDef_1290 H = coreArithmeticDef_1290 H := by
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem sum_le_lem_4 (h : H * H * H = H) (e : H * W - W * H = -W) : W * coreArithmeticDef_2384 H = 0 ∧ coreArithmeticDef_1290 H * W = 0 ∧ W ^ 3 = 0 := by
  have linear_recurrence_eq_lem_486 : W * coreArithmeticDef_2384 H = 0 := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have linear_recurrence_eq_lem_500 : W * W * H = W * W := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_486 * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨linear_recurrence_eq_lem_486, ?_, ?_⟩
  · linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_500 * W + W * W * e
theorem convexMeasureDef_370 (h : H * H * H = H) (e : H * H' - H' * H = H - H') : coreArithmeticDef_1290 H * coreArithmeticDef_1290 H' = coreArithmeticDef_1290 H ∧ coreArithmeticDef_2384 H' * coreArithmeticDef_2384 H = coreArithmeticDef_2384 H := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := sum_le_lem_4 (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : coreArithmeticDef_1290 H * H' = coreArithmeticDef_1290 H := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) linear_recurrence_eq_lem_500 + (2 : ℂ)⁻¹ • h
  have b : H' * coreArithmeticDef_2384 H = -coreArithmeticDef_2384 H := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) linear_recurrence_eq_lem_486 + (2 : ℂ)⁻¹ • h
  generalize coreArithmeticDef_1290 H = P at a ⊢
  generalize coreArithmeticDef_2384 H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem matrix_linear_eq_lem_2540 (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem CoreArithmeticNs2718.mvpoly_poly_eq_lem_4 (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : CoreArithmeticNs2718 H v) : CoreArithmeticNs2718 H' v := by
  obtain ⟨f1, f2⟩ := convexMeasureDef_370 h e
  obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := convexMeasureDef_370 h' (matrix_linear_eq_lem_2540 e)
  constructor
  · linear_combination (norm := noncomm_ring) coreArithmeticDef_1290 H' * k.1 * (1 - coreArithmeticDef_1290 H') - linear_recurrence_eq_lem_228 * v * (1 - coreArithmeticDef_1290 H') - coreArithmeticDef_1290 H' * coreArithmeticDef_1290 H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - coreArithmeticDef_2384 H') * k.2 * coreArithmeticDef_2384 H' - (1 - coreArithmeticDef_2384 H') * v * linear_recurrence_eq_lem_836 - f2 * v * coreArithmeticDef_2384 H * coreArithmeticDef_2384 H'
theorem core_arithmetic_eq_lem_24374 (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem core_arithmetic_eq_lem_15668 (e : g' * g = 1) : coreArithmeticDef_1290 (g * H * g') = g * coreArithmeticDef_1290 H * g' := by
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem core_arithmetic_eq_lem_17558 (e : g' * g = 1) : coreArithmeticDef_2384 (g * H * g') = g * coreArithmeticDef_2384 H * g' := by
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem core_arithmetic_iff_lem_328 (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : CoreArithmeticNs2718 (g * H * g') v ↔ CoreArithmeticNs2718 H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [CoreArithmeticNs2718, CoreArithmeticNs2718, core_arithmetic_eq_lem_15668 e, core_arithmetic_eq_lem_17558 e, ← z (coreArithmeticDef_1290 H * _ * _), ← z ((1 - coreArithmeticDef_2384 H) * _ * _)]
  generalize coreArithmeticDef_1290 H = P
  generalize coreArithmeticDef_2384 H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def matrixLinearDef_1088 (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem core_arithmetic_eq_lem_2490 {A : 𝔸} (h : A ^ 3 = 0) : matrixLinearDef_1088 A * matrixLinearDef_1088 (-A) = 1 := by
  simp only [matrixLinearDef_1088]
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem core_arithmetic_eq_lem_11994 {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : matrixLinearDef_1088 (A + B) = matrixLinearDef_1088 A * matrixLinearDef_1088 B := by
  simp only [matrixLinearDef_1088]
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem core_arithmetic_eq_lem_13966 {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    matrixLinearDef_1088 A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * matrixLinearDef_1088 A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [matrixLinearDef_1088]
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end PureShimura.L
