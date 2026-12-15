module

public import Proofs.PolynomialRings.PolynomialRingsNs2332PolynomialRings548

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open MvPolynomial Corollaries.CoreArithmeticNs1128

private def mvpolyPolyDerivDef_24 (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1148 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    mvpolyPolyDerivDef_24 P v (p + q) = mvpolyPolyDerivDef_24 P v p + mvpolyPolyDerivDef_24 P v q := by
  simp [mvpolyPolyDerivDef_24, mul_add, Finset.sum_add_distrib]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_518 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    mvpolyPolyDerivDef_24 P v (p - q) = mvpolyPolyDerivDef_24 P v p - mvpolyPolyDerivDef_24 P v q := by
  simp [mvpolyPolyDerivDef_24, mul_sub, Finset.sum_sub_distrib]

private lemma mvpoly_poly_eq_zero_lem_36 (P v) : mvpolyPolyDerivDef_24 P v 1 = 0 := by
  simp [mvpolyPolyDerivDef_24]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_484 (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    mvpolyPolyDerivDef_24 P v (p ^ 2) = 2 * aeval P p * mvpolyPolyDerivDef_24 P v p := by
  simp only [mvpolyPolyDerivDef_24, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma matrix_linear_eq_zero_lem_962 (P v) (j : Fin 4) : mvpolyPolyDerivDef_24 P v (X (.inl j)) = 0 := by
  simp [mvpolyPolyDerivDef_24]

private lemma mvpoly_poly_deriv_eq_lem_124 (P v) (l₀ : Fin 2 ⊕ Fin 10) : mvpolyPolyDerivDef_24 P v (X (.inr l₀)) = v l₀ := by
  rw [mvpolyPolyDerivDef_24, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma deriv_eq_of_mvpoly_poly_lem_138 (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = mvpolyPolyDerivDef_24 P (Pi.single l₀ 1) p := by
  rw [mvpolyPolyDerivDef_24, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def sumDef_348 : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma sum_eq_lem_2086 (c : Fin 3) (P v) :
    mvpolyPolyDerivDef_24 P v (mvpolyPolyDef_1378 c 0) = 2 * ∑ i, P (.inr (mvpolyPolyWeightedHomogDef_2 c i)) * v (mvpolyPolyWeightedHomogDef_2 c i) := by
  simp [mvpolyPolyDef_1378, polynomial_rings_eq_of_mvpoly_poly_lem_1148, polynomial_rings_eq_of_mvpoly_poly_lem_518, matrix_linear_eq_of_mvpoly_poly_lem_484, matrix_linear_eq_zero_lem_962, mvpoly_poly_deriv_eq_lem_124, Fin.sum_univ_three]
  ring

private lemma matrix_linear_eq_lem_13160 (c : Fin 3) (P v) (k : Fin 9) :
    mvpolyPolyDerivDef_24 P v (mvpolyPolyDef_1378 c k.succ) = v (.inr k.succ) - v (mvpolyPolyWeightedHomogDef_2 c (sumDef_348 k)) := by
  fin_cases k <;>
    simp [mvpolyPolyDef_1378, sumDef_348, polynomial_rings_eq_of_mvpoly_poly_lem_1148, polynomial_rings_eq_of_mvpoly_poly_lem_518, mvpoly_poly_eq_zero_lem_36, matrix_linear_eq_zero_lem_962, mvpoly_poly_deriv_eq_lem_124]

private lemma matrix_det_deriv_ne_lem (c i : Fin 3) (k : Fin 9) : mvpolyPolyWeightedHomogDef_2 c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [mvpolyPolyWeightedHomogDef_2, eq_comm, Fin.succ_ne_zero]

private lemma matrix_det_deriv_eq_lem_8 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (mvpolyPolyDef_1378 c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, deriv_eq_of_mvpoly_poly_lem_138, matrix_linear_eq_lem_13160,
    Matrix.one_apply]
  simp [Pi.single_apply, matrix_det_deriv_ne_lem]

private lemma deriv_eq_zero_lem_86 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (mvpolyPolyDef_1378 c 0)) = 0 := by
  simp [deriv_eq_of_mvpoly_poly_lem_138, sum_eq_lem_2086, matrix_det_deriv_ne_lem]

private lemma matrix_linear_ne_lem_18 (c : Fin 3) : mvpolyPolyWeightedHomogDef_2 c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma deriv_ne_lem {c i : Fin 3} (h : i ≠ c) : mvpolyPolyWeightedHomogDef_2 c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [mvpolyPolyWeightedHomogDef_2]

private lemma deriv_eq_lem_60 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (mvpolyPolyDef_1378 c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [deriv_eq_of_mvpoly_poly_lem_138, sum_eq_lem_2086, Finset.sum_eq_single c]
  · rw [matrix_linear_ne_lem_18, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [deriv_ne_lem hi]
  · simp

private lemma matrix_linear_lt_lem_304 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : polynomialRingsDef_914 c x x₀ (mvpolyPolyWeightedHomogDef_2 c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def matrixLinearDef_354 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = polynomialRingsDef_548 c a then 1 else if j = c then -(x (polynomialRingsDef_548 c a) : ℚ) / x c else 0

private def matrixLinearDef_1350 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => matrixLinearDef_354 c x a (polynomialRingsDef_548 c t))
    (Fin.cons (matrixLinearDef_354 c x a c) fun k => matrixLinearDef_354 c x a (sumDef_348 k))

private lemma matrix_linear_eq_lem_10258 (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    matrixLinearDef_1350 c x a (mvpolyPolyWeightedHomogDef_2 c i) = matrixLinearDef_354 c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem matrix_linear_ne_zero_lem_458 : IsPolynomialRingsExistsPred446 := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨matrixLinearDef_1350 c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [coreArithmeticDef_812, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [mvpolyPolyDef_1378, polynomialRingsDef_686, polynomialRingsDef_914, mvpolyPolyWeightedHomogDef_2, polynomialRingsDef_548] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, matrix_det_deriv_eq_lem_8]
      simp only [Matrix.of_apply, deriv_eq_lem_60, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, deriv_eq_zero_lem_86, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [matrixLinearDef_1350, matrixLinearDef_354, polynomialRingsDef_548]
  · intro s i
    show mvpolyPolyDerivDef_24 _ (matrixLinearDef_1350 c x s) (mvpolyPolyDef_1378 c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [sum_eq_lem_2086]
      simp only [Sum.elim_inr, matrix_linear_lt_lem_304, matrix_linear_eq_lem_10258]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [matrixLinearDef_354, polynomialRingsDef_548, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [matrix_linear_eq_lem_13160, matrix_linear_eq_lem_10258]
      simp [matrixLinearDef_1350]

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
