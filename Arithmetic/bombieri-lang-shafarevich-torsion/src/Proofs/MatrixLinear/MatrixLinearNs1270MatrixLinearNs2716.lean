import Proofs.MatrixLinear.MatrixLinearNs1270MatrixIff154

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def MatrixLinearNs2716 (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def matrixMatrixDef_208 (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem matrix_exists_lem_32 (A : Matrix a b ℤ) : MatrixLinearNs2716 (matrixMatrixDef_208 A) := fun i j => ⟨A i j, rfl⟩
theorem MatrixLinearNs2716.ex {A : Matrix a b ℚ} (h : MatrixLinearNs2716 A) : ∃ B, matrixMatrixDef_208 B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem MatrixLinearNs2716.add {A B : Matrix a b ℚ} (h : MatrixLinearNs2716 A) (h' : MatrixLinearNs2716 B) : MatrixLinearNs2716 (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem MatrixLinearNs2716.core_arithmetic_prop_lem_12 {A B : Matrix a b ℚ} (h : MatrixLinearNs2716 A) (h' : MatrixLinearNs2716 B) : MatrixLinearNs2716 (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem MatrixLinearNs2716.mvpoly_poly_eq_lem_14 {A : Matrix a b ℚ} (h : MatrixLinearNs2716 A) : MatrixLinearNs2716 (-A) := fun i j => neg_mem (h i j)
theorem MatrixLinearNs2716.mvpoly_poly_eq_lem_4 {A : Matrix a b ℚ} (h : MatrixLinearNs2716 A) : MatrixLinearNs2716 Aᵀ := fun i j => h j i
theorem MatrixLinearNs2716.matrix_linear_le_lem_2338 {A : Matrix a b ℚ} (h : MatrixLinearNs2716 A) (e : c → a) (f : d → b) : MatrixLinearNs2716 (A.submatrix e f) := fun _ _ => h _ _
theorem MatrixLinearNs2716.smul {A : Matrix a b ℚ} (h : MatrixLinearNs2716 A) (n : ℕ) : MatrixLinearNs2716 ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem MatrixLinearNs2716.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : MatrixLinearNs2716 A) (h' : MatrixLinearNs2716 B) : MatrixLinearNs2716 (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem MatrixLinearNs2716.tensorKronecker {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : MatrixLinearNs2716 A) (h' : MatrixLinearNs2716 B) : MatrixLinearNs2716 (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem matrix_eq_lem_1422 : MatrixLinearNs2716 (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem matrix_eq_lem_1486 [DecidableEq a] : MatrixLinearNs2716 (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem matrix_linear_prop_of_matrix_lem_234 {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : MatrixLinearNs2716 A) (h2 : MatrixLinearNs2716 B)
    (h3 : MatrixLinearNs2716 C) (h4 : MatrixLinearNs2716 D) : MatrixLinearNs2716 (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem matrix_linear_ne_zero_of_matrix_lem_12 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ MatrixLinearNs2716 ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact matrix_exists_lem_32 _
theorem matrix_eq_lem_2654 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : matrixMatrixDef_208 (A * B) = matrixMatrixDef_208 A * matrixMatrixDef_208 B := by
  ext i j; simp [matrixMatrixDef_208, mul_apply]
theorem matrix_eq_lem_88 [DecidableEq a] : matrixMatrixDef_208 (1 : Matrix a a ℤ) = 1 := by ext i j; simp [matrixMatrixDef_208, one_apply]
theorem matrix_eq_lem_642 (A B : Matrix a b ℤ) : matrixMatrixDef_208 (A + B) = matrixMatrixDef_208 A + matrixMatrixDef_208 B := by ext i j; simp [matrixMatrixDef_208]
theorem matrix_eq_lem_1848 (A : Matrix a b ℤ) : matrixMatrixDef_208 (-A) = -matrixMatrixDef_208 A := by ext i j; simp [matrixMatrixDef_208]
theorem matrix_eq_lem_1084 (n : ℕ) (A : Matrix a b ℤ) : matrixMatrixDef_208 (n • A) = (n : ℚ) • matrixMatrixDef_208 A := by
  ext i j; rw [matrixMatrixDef_208, matrixMatrixDef_208, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem matrix_linear_eq_of_matrix_lem_514 {A B : Matrix a b ℤ} (h : matrixMatrixDef_208 A = matrixMatrixDef_208 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem matrix_abs_lt_lem_38 [DecidableEq a] : matrixMatrixDef_208 (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, matrixMatrixDef_208, one_apply]
theorem matrix_exists_lem_38 {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_exists_lem_18 (E E' : Matrix ι ι ℚ) (z : MatrixLinearNs2716 E) (z' : MatrixLinearNs2716 E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), MatrixLinearNs2716 P ∧ MatrixLinearNs2716 P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := matrix_exists_lem_202 E E' (matrix_linear_eq_of_matrix_lem_514 (by rw [matrix_eq_lem_1848, ← h]; rfl)) (matrix_linear_eq_of_matrix_lem_514 (by rw [matrix_eq_lem_2654, hi, matrix_eq_lem_88]))
  exact ⟨G, matrixMatrixDef_208 P, matrixMatrixDef_208 P', matrix_exists_lem_32 _, matrix_exists_lem_32 _, by rw [← matrix_eq_lem_2654, a, matrix_eq_lem_88], by rw [← matrix_eq_lem_2654, b, matrix_eq_lem_88],
    by rw [← matrix_abs_lt_lem_38, ← c, matrix_eq_lem_2654, matrix_eq_lem_2654]; rfl⟩

theorem card_prod_ne_zero_lem (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, MatrixLinearNs2716 I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨matrixMatrixDef_208 !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], matrix_exists_lem_32 _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [matrixMatrixDef_208, mul_apply, Fin.sum_univ_four] <;> ring

abbrev MonoAbsStruct := Fin 4 ⊕ Fin 4
theorem matrix_eq_zero_lem_78 (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix MonoAbsStruct MonoAbsStruct ℚ, (MatrixLinearNs2716 p₁ ∧ MatrixLinearNs2716 p₂ ∧ MatrixLinearNs2716 q₁ ∧ MatrixLinearNs2716 q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := card_prod_ne_zero_lem s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨matrix_linear_prop_of_matrix_lem_234 matrix_eq_lem_1486 matrix_eq_lem_1422 z matrix_eq_lem_1422, matrix_linear_prop_of_matrix_lem_234 matrix_eq_lem_1422 matrix_eq_lem_1422 matrix_eq_lem_1422 matrix_eq_lem_1486, matrix_linear_prop_of_matrix_lem_234 matrix_eq_lem_1486 matrix_eq_lem_1422 matrix_eq_lem_1422 matrix_eq_lem_1422,
      matrix_linear_prop_of_matrix_lem_234 matrix_eq_lem_1422 matrix_eq_lem_1422 z.mvpoly_poly_eq_lem_14 matrix_eq_lem_1486⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, core_arithmetic_le_lem_4728]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, core_arithmetic_le_lem_2850]; simp [add_smul]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_66 (S S' : Matrix ι ι ℚ) (z : MatrixLinearNs2716 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × MonoAbsStruct) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × MonoAbsStruct) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, MatrixLinearNs2716 x → MatrixLinearNs2716 (S * x * S') → MatrixLinearNs2716 (Q' * (x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), MatrixLinearNs2716 p ∧ MatrixLinearNs2716 i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × MonoAbsStruct) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × MonoAbsStruct) ℚ) (q₁ p₂ : Matrix MonoAbsStruct MonoAbsStruct ℚ),
          (MatrixLinearNs2716 R ∧ MatrixLinearNs2716 R' ∧ MatrixLinearNs2716 q₁ ∧ MatrixLinearNs2716 p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, sum_eq_lem_1310⟩ := matrix_linear_ne_zero_of_matrix_lem_12 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, t8, t9⟩ := matrix_eq_zero_lem_78 s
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
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 core_arithmetic_le_lem_5742 => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.matrix_linear_le_lem_2338 _ _, r2.matrix_linear_le_lem_2338 _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, matrix_linear_mem_lem_616, matrix_linear_ne_zero_lem_38⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, matrix_linear_le_lem_238, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, matrix_linear_le_lem_1950]
  · rw [← val_fld_864, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((core_arithmetic_le_lem_5742.tensorKronecker matrix_linear_mem_lem_616).add (x1.tensorKronecker matrix_linear_ne_zero_lem_38))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, matrix_linear_le_lem_238, one_mul, Matrix.mul_assoc, matrix_linear_le_lem_238, mul_one]
    ext i j; simp [t8, t9]

theorem polynomial_rings_ne_zero_of_matrix_abs_lem (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end PureShimura.MatrixLinearNs1270
