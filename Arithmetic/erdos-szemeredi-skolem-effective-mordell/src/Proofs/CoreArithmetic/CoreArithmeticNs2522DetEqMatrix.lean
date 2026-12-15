import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixAbs4

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g} {s : CoreArithmeticNs1942 g M} {c d : ℂ}

private theorem det_eq_of_matrix_lem_136 (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem CoreArithmeticNs1942.CoreArithmeticNs3430.value_2 (h : s.CoreArithmeticNs3430 c d P Q) (r : PolynomialRingsStruct48 g M) (e : Bool) :
    derivAbsDef_20 M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.polynomial_rings_eq_lem_4394 Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem CoreArithmeticNs1942.CoreArithmeticNs3430.absDef_574 (h : s.CoreArithmeticNs3430 c d P Q) (f : PolynomialRingsStruct196 g → PolynomialRingsStruct48 g M) :
    detDef_20 M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.polynomial_rings_eq_lem_4394 Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, IsConvexMeasureExistsPred82⟩, h⟩ := h
  have e : (of fun i => derivAbsDef_20 M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.polynomial_rings_eq_lem_4394 Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have diff_det_eq_of_matrix_lem_6 : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, IsConvexMeasureExistsPred82]
    ring
  rw [detDef_20, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, diff_det_eq_of_matrix_lem_6]
  ring

theorem CoreArithmeticNs1942.CoreArithmeticNs3430.abs_le_lem_6 (h : s.CoreArithmeticNs3430 c d P Q) (f : Option (Fin g) → MatrixLinearNs1568 (Fin g) M) :
    detDef_32 M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.polynomial_rings_eq_lem_4394 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => derivAbsDef_20 M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.polynomial_rings_eq_lem_4394 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.polynomial_rings_eq_lem_4394 Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, derivAbsDef_20]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [detDef_32, e, det_smul, det_mul, det_eq_of_matrix_lem_136, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem core_arithmetic_eq_zero_lem_230 {f : PolynomialRingsStruct196 g → PolynomialRingsStruct48 g M} (h : ∀ i, ¬ (f i).isRight) (P : MatrixStruct36 g) :
    detDef_20 M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [derivAbsDef_20, h i]

end CoreArithmeticNs2522
