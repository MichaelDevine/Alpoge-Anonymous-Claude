import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearNs2716

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs2398
open Matrix PureShimura.MatrixLinearNs1270
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def matrixMatrixDef_98 (φ : MonoAbsStruct → Matrix ι μ R) : Matrix (ι × MonoAbsStruct) μ R := of fun a c => φ a.2 a.1 c
theorem matrix_eq_lem_1122 [Fintype μ] (φ : MonoAbsStruct → Matrix ι μ R) (u : Matrix μ ν R) : matrixMatrixDef_98 φ * u = matrixMatrixDef_98 fun b => φ b * u := rfl
variable [Fintype ι]
theorem matrix_sum_eq_lem_88 (x : Matrix ι ι R) (φ : MonoAbsStruct → Matrix ι μ R) : x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct R) * matrixMatrixDef_98 φ = matrixMatrixDef_98 fun b => x * φ b := by
  ext a c; simp only [matrixMatrixDef_98, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem matrix_sum_eq_lem_92 (φ : MonoAbsStruct → Matrix ι μ R) (ψ : MonoAbsStruct → Matrix ι ν R) : (matrixMatrixDef_98 φ)ᵀ * matrixMatrixDef_98 ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [matrixMatrixDef_98, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def core_arithmetic_eq_lem_154 (v : MonoAbsStruct → R) : Matrix (ι × MonoAbsStruct) ι R := matrixMatrixDef_98 fun b => v b • 1
theorem matrix_eq_lem_2706 (x : Matrix ι ι R) (v : MonoAbsStruct → R) : x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct R) * core_arithmetic_eq_lem_154 ι v = core_arithmetic_eq_lem_154 ι v * x := by
  simp only [core_arithmetic_eq_lem_154, matrix_sum_eq_lem_88, matrix_eq_lem_1122, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem matrix_eq_lem_2590 (x : Matrix ι ι R) (v : MonoAbsStruct → R) : (core_arithmetic_eq_lem_154 ι v)ᵀ * x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct R) = x * (core_arithmetic_eq_lem_154 ι v)ᵀ := by
  have := congrArg transpose (matrix_eq_lem_2706 xᵀ v)
  rwa [transpose_mul, transpose_mul, matrix_exists_lem_38, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matrix_exists_lem_16 (S S' : Matrix ι ι ℚ) (z : MatrixLinearNs2716 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × MonoAbsStruct) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × MonoAbsStruct) ℚ) (v w : MonoAbsStruct → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, MatrixLinearNs2716 x → MatrixLinearNs2716 (S * x * S') → MatrixLinearNs2716 (Q' * (x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q)) ∧
      MatrixLinearNs2716 Q' ∧ MatrixLinearNs2716 (Q' * core_arithmetic_eq_lem_154 ι v) ∧ MatrixLinearNs2716 ((core_arithmetic_eq_lem_154 ι w)ᵀ * Q) ∧ (core_arithmetic_eq_lem_154 ι w)ᵀ * core_arithmetic_eq_lem_154 ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, sum_eq_lem_1310⟩ := matrix_linear_ne_zero_of_matrix_lem_12 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, -, t9⟩ := matrix_eq_zero_lem_78 s
  generalize ((s + 1 : ℕ) : ℚ) = n at sum_eq_lem_1310 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, matrix_linear_eq_lem_12402, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, matrix_exists_lem_38, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', matrix_linear_prop_lem_1706,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, matrix_exists_lem_38, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', matrix_linear_eq_lem_1684,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864⟩ := matrix_exists_lem_18 (Pᵀ * (S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((matrix_eq_lem_1486.mvpoly_poly_eq_lem_14.mul sum_eq_lem_1310).tensorKronecker matrix_linear_mem_lem_616).add (matrix_eq_lem_1486.mvpoly_poly_eq_lem_14.tensorKronecker (matrix_linear_mem_lem_1776.mvpoly_poly_eq_lem_4.mul matrix_linear_ne_zero_lem_38))).add
      (matrix_eq_lem_1486.tensorKronecker (matrix_linear_ne_zero_lem_38.mvpoly_poly_eq_lem_4.mul matrix_linear_mem_lem_1776))).add (z.tensorKronecker (matrix_linear_ne_zero_lem_38.mvpoly_poly_eq_lem_4.mul matrix_linear_ne_zero_lem_38)))
    (by rw [e2]; exact (((z.mvpoly_poly_eq_lem_4.tensorKronecker (matrix_linear_mem_lem_616.mul matrix_linear_mem_lem_616.mvpoly_poly_eq_lem_4)).add (matrix_eq_lem_1486.tensorKronecker (matrix_linear_mem_lem_616.mul polynomialRingsDef_754.mvpoly_poly_eq_lem_4))).add
      (matrix_eq_lem_1486.mvpoly_poly_eq_lem_14.tensorKronecker (polynomialRingsDef_754.mul matrix_linear_mem_lem_616.mvpoly_poly_eq_lem_4))).add (sum_eq_lem_1310.tensorKronecker matrix_linear_ne_zero_lem_38))
    (by
      have : (-S) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) = -(S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, matrix_exists_lem_38, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have matrixMatrixDef_106 : MatrixLinearNs2716 (R' * P') := r2.mul (hP' ▸ (z.tensorKronecker matrix_linear_mem_lem_616).add (matrix_eq_lem_1486.tensorKronecker polynomialRingsDef_754))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 core_arithmetic_le_lem_5742 => ?_, matrixMatrixDef_106,
    matrixMatrixDef_106.mul fun a c => mul_mem (matrix_linear_ne_zero_lem_38 _ _) (matrix_eq_lem_1486 _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, matrix_linear_le_lem_238, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, matrix_linear_le_lem_1950]
  · rw [← val_fld_864, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((core_arithmetic_le_lem_5742.tensorKronecker matrix_linear_mem_lem_616).add (x1.tensorKronecker matrix_linear_ne_zero_lem_38))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (core_arithmetic_eq_lem_154 ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [core_arithmetic_eq_lem_154, matrixMatrixDef_98, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ matrix_eq_lem_1486.tensorKronecker matrix_linear_ne_zero_lem_38 : MatrixLinearNs2716 ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).matrix_linear_le_lem_2338 (·, .inr 0) id).mul r1
  · rw [core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, matrix_sum_eq_lem_92]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← matrix_linear_lt_lem_352, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := MatrixLinearNs2716 ((D : ℚ) ^ n • A)
theorem artin_galois_eq_zero_lem {A : Matrix a b ℚ} : V D 0 A ↔ MatrixLinearNs2716 A := by rw [V, zpow_zero, one_smul]
theorem V.core_arithmetic_prop_lem_12 {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact MatrixLinearNs2716.core_arithmetic_prop_lem_12 h k
theorem V.mvpoly_poly_eq_lem_4 {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := MatrixLinearNs2716.mvpoly_poly_eq_lem_4 h
theorem V.matrix_linear_le_lem_2338 {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := MatrixLinearNs2716.matrix_linear_le_lem_2338 h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := MatrixLinearNs2716.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.core_arithmetic_eq_of_matrix_lem_184 (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : MatrixLinearNs2716 A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := MatrixLinearNs2716.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem core_arithmetic_exists_of_matrix_lem_12 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := matrix_linear_ne_zero_of_matrix_lem_12 A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem core_arithmetic_eq_of_matrix_lem_328 (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (matrixMatrixDef_208 A - matrixMatrixDef_208 B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, matrixMatrixDef_208, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def matrixMatrixDef_14 (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem matrix_eq_lem_692 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_eq_lem_608 [DecidableEq a] : matrixMatrixDef_14 (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_lt_lem_40 (v : MonoAbsStruct → ℚ) : matrixMatrixDef_14 (core_arithmetic_eq_lem_154 ι v) = core_arithmetic_eq_lem_154 ι fun b => (v b : ℝ) := by
  ext i j; simp only [matrixMatrixDef_14, core_arithmetic_eq_lem_154, matrixMatrixDef_98, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × MonoAbsStruct) μ ℚ} {Ψ : Matrix μ (ι × MonoAbsStruct) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (h_step_hyp_63352 : MatrixLinearNs2716 S) (card_iff_lem_18 : MatrixLinearNs2716 r) (h_step_hyp_11846 : MatrixLinearNs2716 r') (vS : V D 1 S') (h_step_hyp_4656 : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * Φ))) (matrix_linear_eq_lem_12938 : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) ∧ MatrixLinearNs2716 (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) := by
    have := c1.mul o h_step_hyp_4656
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) := by
    have : V D (-1) _ := (h_step_hyp_4656.mvpoly_poly_eq_lem_4.mul o c2).mul o h_step_hyp_4656
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have matrixMatrixDef_34 := card_iff_lem_18.tensorKronecker (matrix_eq_lem_1486 (a := MonoAbsStruct))
  have val_fld_6270 : MatrixLinearNs2716 X := sub_add_cancel X _ ▸ (y.core_arithmetic_eq_of_matrix_lem_184 o (by omega)).add matrixMatrixDef_34
  have zmodDef_278 : V D 0 _ := artin_galois_eq_zero_lem.2 (h_step_hyp_63352.tensorKronecker (matrix_eq_lem_1486 (a := MonoAbsStruct)))
  have w := ((x.core_arithmetic_prop_lem_12 ((y.mvpoly_poly_eq_lem_4.mul o zmodDef_278).mul o (artin_galois_eq_zero_lem.2 val_fld_6270))).core_arithmetic_prop_lem_12 (((artin_galois_eq_zero_lem.2 matrixMatrixDef_34.mvpoly_poly_eq_lem_4).mul o zmodDef_278).mul o y)).matrix_linear_le_lem_2338 (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * X - k • S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * X -
      (r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ))ᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) - k • S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) = (r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ))ᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) by
      simp only [matrix_exists_lem_38, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) - k • S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have abs_mem_lem_412 : MatrixLinearNs2716 (k • r'ᵀ) := fun a b => zsmul_mem (h_step_hyp_11846 b a) k
  have := (((((artin_galois_eq_zero_lem.2 h_step_hyp_11846.mvpoly_poly_eq_lem_4).mul o w).mul o vS).core_arithmetic_eq_of_matrix_lem_184 o (by omega)).add abs_mem_lem_412).core_arithmetic_prop_lem_12 ((((matrix_linear_eq_lem_12938.mvpoly_poly_eq_lem_4.mul o (artin_galois_eq_zero_lem.2 h_step_hyp_63352)).mul o (artin_galois_eq_zero_lem.2 card_iff_lem_18)).mul o vS).core_arithmetic_eq_of_matrix_lem_184 o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem matrix_linear_prop_of_matrix_lem {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (matrix_eq_zero_lem_168 : ∑ i, (matrixMatrixDef_208 (φ i))ᵀ * E * matrixMatrixDef_208 (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, matrixMatrixDef_14 (matrixMatrixDef_208 (φ i)) * x = j * matrixMatrixDef_14 (matrixMatrixDef_208 (φ i))) → matrixMatrixDef_14 α * x = y * matrixMatrixDef_14 α → matrixMatrixDef_14 (matrixMatrixDef_208 a) * j = y * matrixMatrixDef_14 (matrixMatrixDef_208 a) ∧ matrixMatrixDef_14 (matrixMatrixDef_208 b) * y = j * matrixMatrixDef_14 (matrixMatrixDef_208 b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → MatrixLinearNs2716 (α * matrixMatrixDef_208 U * α⁻¹) := by
  obtain ⟨m, m0, prop_fld_264⟩ := matrix_linear_ne_zero_of_matrix_lem_12 E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have h_step_hyp_63352 : MatrixLinearNs2716 S := hS ▸ prop_fld_264.smul m
  obtain ⟨e⟩ : Nonempty (MonoAbsStruct ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • matrixMatrixDef_208 (matrixMatrixDef_98 fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) * Φ = J _ ℚ := by
    rw [← matrix_eq_zero_lem_168, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show matrixMatrixDef_208 (matrixMatrixDef_98 fun b => φ (e b)) = matrixMatrixDef_98 fun b => matrixMatrixDef_208 (φ (e b)) from rfl, matrix_sum_eq_lem_88, matrix_sum_eq_lem_92]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have linear_recurrence_eq_lem_228 : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', linear_recurrence_eq_lem_836⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at linear_recurrence_eq_lem_228
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at linear_recurrence_eq_lem_228
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun linear_recurrence_eq_lem_228 (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824, core_arithmetic_exists_lem_160⟩ := matrix_exists_lem_16 S S' h_step_hyp_63352 (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) linear_recurrence_eq_lem_836
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have core_arithmetic_iff_lem_206 : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, linear_recurrence_eq_lem_228, Matrix.one_mul, core_arithmetic_exists_lem_182]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, witt_subspace_eq_lem_336, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← matrix_linear_ne_zero_lem_334]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_8902.ex
    obtain ⟨b, hb⟩ := h_le_hyp_9824.ex
    refine ⟨a, b, matrix_linear_eq_of_matrix_lem_514 (by rw [matrix_eq_lem_2654, ha, hb, matrix_eq_lem_88, Matrix.mul_assoc, ← Matrix.mul_assoc Q, witt_subspace_eq_lem_336, Matrix.one_mul, core_arithmetic_exists_lem_160]), fun j x y hj s2 => ?_⟩
    have g1 : matrixMatrixDef_14 Φ * x = j ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℝ) * matrixMatrixDef_14 Φ := by
      rw [show matrixMatrixDef_14 Φ = (m : ℝ)⁻¹ • matrixMatrixDef_98 fun b => matrixMatrixDef_14 (matrixMatrixDef_208 (φ (e b))) by rw [hΦ]; ext; simp [matrixMatrixDef_14, matrixMatrixDef_208, matrixMatrixDef_98], Matrix.smul_mul, Matrix.mul_smul, matrix_sum_eq_lem_88, matrix_eq_lem_1122]
      simp only [hj]
    have g2 : y = matrixMatrixDef_14 Q' * (j ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℝ) * matrixMatrixDef_14 Q) := by
      rw [← mul_one y, ← matrix_eq_lem_608, ← core_arithmetic_iff_lem_206, matrix_eq_lem_692, ← mul_assoc, ← s2, matrix_eq_lem_692, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixMatrixDef_14 Φ), g1, Matrix.mul_assoc,
        ← matrix_eq_lem_692, ← Matrix.mul_assoc Φ, linear_recurrence_eq_lem_228, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_eq_lem_692, ← Matrix.mul_assoc Q, witt_subspace_eq_lem_336, Matrix.one_mul, matrix_eq_lem_692, matrix_lt_lem_40, matrix_eq_lem_2706, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← matrix_eq_lem_692, Matrix.mul_assoc _ Q, witt_subspace_eq_lem_336, Matrix.mul_one, matrix_eq_lem_692, show matrixMatrixDef_14 (core_arithmetic_eq_lem_154 ι w)ᵀ = (matrixMatrixDef_14 (core_arithmetic_eq_lem_154 ι w))ᵀ from rfl, matrix_lt_lem_40,
        ← Matrix.mul_assoc, matrix_eq_lem_2590, Matrix.mul_assoc]
  obtain ⟨n1, matrix_linear_le_lem_2040, v1⟩ := core_arithmetic_exists_of_matrix_lem_12 S'
  obtain ⟨polynomial_rings_not_lem_24, polynomial_rings_le_lem_1078, v2⟩ := core_arithmetic_exists_of_matrix_lem_12 Ψ
  obtain ⟨convexMeasureDef_106, core_arithmetic_le_lem_1400, v3⟩ := core_arithmetic_exists_of_matrix_lem_12 Q
  obtain ⟨polynomial_rings_le_lem_1608, core_arithmetic_le_lem_2942, matrix_linear_le_lem_1238⟩ := core_arithmetic_exists_of_matrix_lem_12 ((m : ℚ)⁻¹ • (1 : Matrix (ι × MonoAbsStruct) (ι × MonoAbsStruct) ℚ))
  have o : 0 < n1 * polynomial_rings_not_lem_24 * convexMeasureDef_106 * polynomial_rings_le_lem_1608 := by positivity
  refine ⟨_, pow_pos o 3, fun N val_iff_lem_160 U r r' c d1 d2 d3 => ?_⟩
  have c1 := (matrix_linear_le_lem_1238 _ (Dvd.intro_left _ rfl)).mul o (core_arithmetic_eq_of_matrix_lem_328 o val_iff_lem_160 (A := (matrixMatrixDef_98 fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℤ) * matrixMatrixDef_98 fun b => φ (e b)) fun a b => by
    rw [matrix_sum_eq_lem_88]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, matrix_eq_lem_2654, matrix_eq_lem_2654, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show matrixMatrixDef_208 (r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℤ)) = matrixMatrixDef_208 r ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ) by rw [← matrix_eq_lem_88]; ext; exact Int.cast_mul _ _] at c1
  have c2 := core_arithmetic_eq_of_matrix_lem_328 o val_iff_lem_160 d2
  rw [matrix_eq_lem_2654, matrix_eq_lem_2654, show matrixMatrixDef_208 (c • J (Fin G) ℤ) = c • matrixMatrixDef_208 (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, matrix_abs_lt_lem_38, ← f1] at c2
  have matrix_linear_eq_lem_12938 := core_arithmetic_eq_of_matrix_lem_328 o val_iff_lem_160 d3
  rw [matrix_eq_lem_2654, matrix_eq_lem_88] at matrix_linear_eq_lem_12938
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 linear_recurrence_eq_lem_836) linear_recurrence_eq_lem_228 h_step_hyp_63352 (matrix_exists_lem_32 r) (matrix_exists_lem_32 r') (v1 _ ⟨polynomial_rings_not_lem_24 * convexMeasureDef_106 * polynomial_rings_le_lem_1608, by ring⟩) (v2 _ ⟨n1 * convexMeasureDef_106 * polynomial_rings_le_lem_1608, by ring⟩) c1 c2 matrix_linear_eq_lem_12938
  have := ((((artin_galois_eq_zero_lem.2 polynomial_rings_eq_lem_2634).mul o y).mul o (v3 _ ⟨n1 * polynomial_rings_not_lem_24 * polynomial_rings_le_lem_1608, by ring⟩)).core_arithmetic_eq_of_matrix_lem_184 o (by omega)).add (core_arithmetic_exists_lem_1208 _ (matrix_exists_lem_32 r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv core_arithmetic_iff_lem_206]
  simpa only [Matrix.mul_assoc] using this
end TorsionPoints.P.CoreArithmeticNs2398
