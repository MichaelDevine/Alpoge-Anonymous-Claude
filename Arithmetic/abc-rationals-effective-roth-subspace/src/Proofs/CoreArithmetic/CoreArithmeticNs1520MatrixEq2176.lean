module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3752

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1520

variable {C R A B : Type}

theorem matrix_eq_lem_2176 (a : Tag C) : a.mvpoly_poly_eq_lem_14.mvpoly_poly_eq_lem_14 = a := by simp [Tag.mvpoly_poly_eq_lem_14]

theorem core_arithmetic_eq_of_matrix_lem_62 (r : PolynomialRingsNs2058 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.matrix_lt_lem.matrix_lt_lem.N b a m = r.N b a m := by
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact matrix_eq_lem_2176 _

theorem core_arithmetic_lt_lem_292 {r : PolynomialRingsNs2058 C R} {τ t₀ : R} (h : r.CoreArithmeticNs898 τ t₀) : r.matrix_lt_lem.MatrixStruct16 τ t₀ := by
  intro ι κ _ _ b a m c
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  convert h (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem core_arithmetic_eq_lem_21816 (e : TensorLiouvilleTellNs A) (c : ℝ) : (e.up c).matrix_lt_lem = e.matrix_lt_lem.up c := rfl

theorem core_arithmetic_eq_lem_13962 (e : TensorLiouvilleTellNs A) (c t : ℝ) : (e.up c).tensorLiouvilleDef_6 t = (e.tensorLiouvilleDef_6 t).up (t * c) := by
  simp only [TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.tensorLiouvilleDef_6, mul_add]
  rfl

theorem core_arithmetic_eq_lem_11424 (e : TensorLiouvilleTellNs A) (s t : ℝ) : (e.tensorLiouvilleDef_6 s).tensorLiouvilleDef_6 t = e.tensorLiouvilleDef_6 (t * s) := by
  simp only [TensorLiouvilleTellNs.tensorLiouvilleDef_6, smul_smul, mul_assoc]

theorem core_arithmetic_lt_lem_326 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (t : ℝ) : (e.mul f).tensorLiouvilleDef_6 t = (e.tensorLiouvilleDef_6 t).mul (f.tensorLiouvilleDef_6 t) := by
  simp only [TensorLiouvilleTellNs.tensorLiouvilleDef_6, TensorLiouvilleTellNs.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem core_arithmetic_eq_lem_14304 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.mul]
  congr 1
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1520
