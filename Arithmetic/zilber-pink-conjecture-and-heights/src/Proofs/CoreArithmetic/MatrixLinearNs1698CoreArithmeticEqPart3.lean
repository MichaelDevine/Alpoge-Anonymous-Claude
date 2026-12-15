import Proofs.CoreArithmetic.MatrixLinearNs1698MatrixEq200
import Proofs.MatrixLinear.ArtinGaloisNs1838DiffDerivEq
import Proofs.CoreArithmetic.BCoreArithmetic42
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem core_arithmetic_eq_lem_22042 : IsArtinGaloisExistsPred568 := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.core_arithmetic_eq_lem_21248, B.core_arithmetic_eq_lem_21248, B.core_arithmetic_eq_lem_21248, CoreArithmeticNs4000.artinGaloisDef_1422, CoreArithmeticNs4000.artinGaloisDef_1422, CoreArithmeticNs4000.artinGaloisDef_1422,
    tsum_mul_tsum_of_summable_norm (CoreArithmeticNs4000.diff_norm_eq_lem_6 h₀ _) (CoreArithmeticNs4000.diff_norm_eq_lem_6 h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [CoreArithmeticNs4000.term, CoreArithmeticNs4000.term, CoreArithmeticNs4000.term, ← B.artin_galois_eq_lem_10166]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, CoreArithmeticNs4000.complex_analytic_eq_lem_268]
  ring

section matrix_det_ne_zero_of_lin_indep_lem_4
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def matrix_det_ne_zero_of_lin_indep_lem_4 (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem core_arithmetic_eq_of_matrix_lem_758 {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem core_arithmetic_eq_of_matrix_lem_332 (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : matrix_det_ne_zero_of_lin_indep_lem_4 A B * matrix_det_ne_zero_of_lin_indep_lem_4 C D = matrix_det_ne_zero_of_lin_indep_lem_4 (A * C) (B * D) := by
  simp [matrix_det_ne_zero_of_lin_indep_lem_4, fromBlocks_multiply]
theorem abs_lt_lem_278 : matrix_det_ne_zero_of_lin_indep_lem_4 A B + matrix_det_ne_zero_of_lin_indep_lem_4 A' B' = matrix_det_ne_zero_of_lin_indep_lem_4 (A + A') (B + B') := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4])
theorem abs_lt_lem_468 : matrix_det_ne_zero_of_lin_indep_lem_4 A B - matrix_det_ne_zero_of_lin_indep_lem_4 A' B' = matrix_det_ne_zero_of_lin_indep_lem_4 (A - A') (B - B') := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4])
theorem abs_lt_lem_4 : -matrix_det_ne_zero_of_lin_indep_lem_4 A B = matrix_det_ne_zero_of_lin_indep_lem_4 (-A) (-B) := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4])
theorem abs_lt_lem_64 (t : R) : t • matrix_det_ne_zero_of_lin_indep_lem_4 A B = matrix_det_ne_zero_of_lin_indep_lem_4 (t • A) (t • B) := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4])
theorem abs_eq_zero_lem_82 : (matrix_det_ne_zero_of_lin_indep_lem_4 A B)ᵀ = matrix_det_ne_zero_of_lin_indep_lem_4 Aᵀ Bᵀ := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4])
theorem matrix_det_abs_lt_lem_4 {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (matrix_det_ne_zero_of_lin_indep_lem_4 A B).map φ = matrix_det_ne_zero_of_lin_indep_lem_4 (A.map φ) (B.map φ) :=
  core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4, h])
theorem core_arithmetic_eq_of_matrix_det_lem_12 {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (matrix_det_ne_zero_of_lin_indep_lem_4 A B)⁻¹ = matrix_det_ne_zero_of_lin_indep_lem_4 A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [core_arithmetic_eq_of_matrix_lem_332, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [matrix_det_ne_zero_of_lin_indep_lem_4])
theorem core_arithmetic_eq_of_matrix_lem_58 (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (matrix_det_ne_zero_of_lin_indep_lem_4 A₁ B₁) (matrix_det_ne_zero_of_lin_indep_lem_4 A₂ B₂) (matrix_det_ne_zero_of_lin_indep_lem_4 A₃ B₃) (matrix_det_ne_zero_of_lin_indep_lem_4 A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (core_arithmetic_eq_lem_24648 finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4]
theorem split {n : Type} (X : Matrix (artinGaloisDef_1040 (a + b)) n R) : X = convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * ((convexMeasureDef_4 R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * ((convexMeasureDef_4 R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← core_arithmetic_eq_lem_9026 a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem matrix_eq_lem_1156 {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (matrix_linear_le_lem_12 r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [matrix_linear_le_lem_12, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem combinatoricsGraphDef_36 (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem matrix_linear_eq_zero_lem_2 {n : Type} (X : Matrix (artinGaloisDef_1040 a) n R) (Y : Matrix (artinGaloisDef_1040 b) n R) :
    (convexMeasureDef_4 R (Fin.castAdd b : Fin a → _))ᵀ * (convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * X + convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (convexMeasureDef_4 R (Fin.natAdd a : Fin b → _))ᵀ * (convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * X + convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, core_arithmetic_eq_of_inj_lem_44 (Fin.castAdd_injective a b), core_arithmetic_eq_of_inj_lem_44 (Fin.natAdd_injective b a),
    abs_eq_zero_lem_196 combinatoricsGraphDef_36, abs_eq_zero_lem_196 fun x y => (combinatoricsGraphDef_36 y x).symm]
  simp
theorem core_arithmetic_eq_of_matrix_lem_600 {n : Type} (C : AbelianHeightsNs14 a R) (D : AbelianHeightsNs14 b R) (X : Matrix (artinGaloisDef_1040 a) n R) (Y : Matrix (artinGaloisDef_1040 b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * X + convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * Y) =
      convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * (C * X) + convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (matrix_linear_eq_zero_lem_2 X Y).1, (matrix_linear_eq_zero_lem_2 X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem core_arithmetic_eq_of_matrix_lem_196 {m n : Type} (X' : Matrix (artinGaloisDef_1040 a) m R) (Y' : Matrix (artinGaloisDef_1040 b) m R) (X : Matrix (artinGaloisDef_1040 a) n R) (Y : Matrix (artinGaloisDef_1040 b) n R) :
    (convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * X' + convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (convexMeasureDef_4 R (Fin.castAdd b : Fin a → _) * X + convexMeasureDef_4 R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, core_arithmetic_eq_lem_17628, Matrix.mul_assoc, core_arithmetic_eq_lem_17628,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (matrix_linear_eq_zero_lem_2 X Y).1, (matrix_linear_eq_zero_lem_2 X Y).2]
def polynomial_rings_exists_lem_116 (a : ℕ) (C : AbelianHeightsNs14 b R) : AbelianHeightsNs14 (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem core_arithmetic_eq_lem_19914 (C C' : AbelianHeightsNs14 a R) (D D' : AbelianHeightsNs14 b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, matrix_eq_lem_1118 (Fin.castAdd_injective a b), matrix_eq_lem_1118 (Fin.natAdd_injective b a), matrix_eq_zero_lem_82 combinatoricsGraphDef_36,
    matrix_eq_zero_lem_82 fun x y => (combinatoricsGraphDef_36 y x).symm, add_zero, zero_add]
theorem core_arithmetic_mem_lem_530 {C : AbelianHeightsNs14 b R} (h : C ∈ symplecticGroup (Fin b) R) : polynomial_rings_exists_lem_116 a C ∈ symplecticGroup (Fin (a + b)) R := by
  have matrix_eq_zero_lem_168 : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← core_arithmetic_eq_lem_9026 a b, mul_add, tensor_liouville_le_lem_250 (matrix_eq_lem_804 _), tensor_liouville_le_lem_250 (matrix_eq_lem_804 _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, matrix_eq_zero_lem_168, polynomial_rings_exists_lem_116, transpose_add, core_arithmetic_eq_lem_2012, core_arithmetic_eq_lem_2012, core_arithmetic_eq_lem_19914, core_arithmetic_eq_lem_19914, SymplecticGroup.mem_iff.1 h]
  simp
end matrix_det_ne_zero_of_lin_indep_lem_4

theorem sum_eq_lem_1586 {R : Type} [Field R] (p q : OptimalSubvarieties.MatrixLinearNs2262 g₀ r R) (p' q' : OptimalSubvarieties.MatrixLinearNs2262 g₁ r R) :
    matrixLinearDef_962 (convexMeasureDef_4 R (Fin.castAdd g₁ : Fin g₀ → _) * p + convexMeasureDef_4 R (Fin.natAdd g₀ : Fin g₁ → _) * p') (convexMeasureDef_4 R (Fin.castAdd g₁ : Fin g₀ → _) * q + convexMeasureDef_4 R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      matrixLinearDef_962 p q + matrixLinearDef_962 p' q' := by unfold matrixLinearDef_962; rw [core_arithmetic_eq_of_matrix_lem_196, core_arithmetic_eq_of_matrix_lem_196]; abel
theorem core_arithmetic_eq_lem_22602 {τ₀ : ArtinGaloisNs1088 g₀} {τ₁ : ArtinGaloisNs1088 g₁} (h₀ : τ₀ ∈ absDef_314 g₀) (h₁ : τ₁ ∈ absDef_314 g₁) :
    artinGaloisDef_132 (matrix_det_ne_zero_of_lin_indep_lem_4 τ₀ τ₁) = up (Fin.castAdd g₁) (artinGaloisDef_132 τ₀) + up (Fin.natAdd g₀) (artinGaloisDef_132 τ₁) := by
  simp only [artinGaloisDef_132, matrix_det_abs_lt_lem_4 _ _ zero_re, matrix_det_abs_lt_lem_4 _ _ zero_im, core_arithmetic_eq_of_matrix_det_lem_12 h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, core_arithmetic_eq_of_matrix_lem_332,
    abs_lt_lem_278, abs_lt_lem_4, core_arithmetic_eq_of_matrix_lem_58]
theorem matrix_linear_lt_lem_80 (T₀ : ArtinGaloisNs1088 (g₀ + r)) (T₁ : ArtinGaloisNs1088 (g₁ + r)) : tau_2 (zmodDef_96 T₀ T₁) = matrix_det_ne_zero_of_lin_indep_lem_4 (tau_2 T₀) (tau_2 T₁) :=
  core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4, tau_2, zmodDef_96, convex_measure_eq_lem_4402])
theorem core_arithmetic_eq_lem_15662 {T₀ : ArtinGaloisNs1088 (g₀ + r)} {T₁ : ArtinGaloisNs1088 (g₁ + r)} (h₀ : T₀ ∈ absDef_574 g₀ r) (h₁ : T₁ ∈ absDef_574 g₁ r) : core_arithmetic_eq_lem_10620 T₀ T₁ =
    IsConvexMeasureExistsPred2 (matrix_det_ne_zero_of_lin_indep_lem_4 (tau_2 T₀) (tau_2 T₁)) (convexMeasureDef_4 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * polynomial_rings_eq_lem_2610 T₀ + convexMeasureDef_4 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * polynomial_rings_eq_lem_2610 T₁) (matrixLinearDef_1370 T₀ + matrixLinearDef_1370 T₁) := by
  have e2 : submoduleDef_176 (zmodDef_96 T₀ T₁) = matrix_det_ne_zero_of_lin_indep_lem_4 (submoduleDef_176 T₀) (submoduleDef_176 T₁) := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4, submoduleDef_176, zmodDef_96, convex_measure_eq_lem_4402, -Fin.natAdd_eq_addNat])
  have matrix_linear_eq_lem_9940 : (zmodDef_96 T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = matrix_det_ne_zero_of_lin_indep_lem_4 (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := core_arithmetic_eq_of_matrix_lem_758 (by rintro (x | x) (y | y) <;> simp [matrix_det_ne_zero_of_lin_indep_lem_4, zmodDef_96, convex_measure_eq_lem_4402, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((tau_2 T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((tau_2 T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have matrix_linear_eq_lem_662 : polynomial_rings_eq_lem_2610 (zmodDef_96 T₀ T₁) = fromRows (matrix_det_ne_zero_of_lin_indep_lem_4 (polynomial_rings_eq_lem_2610 T₀).toRows₁ (polynomial_rings_eq_lem_2610 T₁).toRows₁) (matrix_det_ne_zero_of_lin_indep_lem_4 (polynomial_rings_eq_lem_2610 T₀).toRows₂ (polynomial_rings_eq_lem_2610 T₁).toRows₂) := by
    simp only [polynomial_rings_eq_lem_2610, matrix_linear_lt_lem_80, e2, matrix_det_abs_lt_lem_4 _ _ zero_re, matrix_det_abs_lt_lem_4 _ _ zero_im, core_arithmetic_eq_of_matrix_det_lem_12 u₀ u₁, core_arithmetic_eq_of_matrix_lem_332, abs_lt_lem_468, abs_lt_lem_4,
      toRows₁_fromRows, toRows₂_fromRows]
  have matrix_linear_eq_lem_8308 : matrixLinearDef_1370 (zmodDef_96 T₀ T₁) = matrix_det_ne_zero_of_lin_indep_lem_4 (matrixLinearDef_1370 T₀) (matrixLinearDef_1370 T₁) := by
    simp only [matrixLinearDef_1370, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, toRows₂_fromRows, matrixMatrixDef_14, matrix_det_abs_lt_lem_4 _ _ ofReal_zero, abs_eq_zero_lem_82, core_arithmetic_eq_of_matrix_lem_332, abs_lt_lem_278, abs_lt_lem_64]
  rw [core_arithmetic_eq_lem_10620, pull, matrix_linear_lt_lem_80, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, show matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 ((matrix_linear_le_lem_12 r).map Int.cast)) = (matrix_linear_le_lem_12 r).map Int.cast by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2],
    show submoduleMatrixMatrixDef_2 ((matrix_linear_le_lem_12 r).map Int.cast) = (matrix_linear_le_lem_12 r).map Int.cast by ext; simp [submoduleMatrixMatrixDef_2]]
  congr 1
  · refine (split _).trans ?_
    rw [matrix_eq_lem_200, matrix_eq_lem_200]
    congr 2 <;> ext (x | x) j <;> simp [matrix_eq_lem_1156, matrix_det_ne_zero_of_lin_indep_lem_4, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (matrix_det_ne_zero_of_lin_indep_lem_4 _ _), ← transpose_mul, matrix_eq_lem_1156, transpose_apply, transpose_apply, matrix_eq_lem_1156, matrix_eq_lem_1156]
    simp [matrix_det_ne_zero_of_lin_indep_lem_4, -Fin.natAdd_eq_addNat]

theorem core_arithmetic_iff_of_matrix_lem_8 {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    CoreArithmeticNs3878 D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ MatrixLinearNs1146 X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem core_arithmetic_iff_of_matrix_lem_4 {D X : ℕ} (h : D ≤ X) {a : AbelianHeightsNs14 g ℚ} {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {v' : Matrix (Fin r) (artinGaloisDef_1040 g) ℚ} {S : MatrixLinearNs1734 r ℚ} :
    MatrixLinearNs1146 X ((D : ℚ) • core_arithmetic_eq_lem_17920 a v v' S 1 1) ↔
      MatrixLinearNs1146 X ((D : ℚ) • a) ∧ MatrixLinearNs1146 X ((D : ℚ) • v) ∧ MatrixLinearNs1146 X ((D : ℚ) • v') ∧ MatrixLinearNs1146 X ((D : ℚ) • S) := by
  have h1 := ArtinGaloisNs1838.matrix_abs_le_lem_22.1 (((ArtinGaloisNs1838.matrix_lt_lem_138 (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [ArtinGaloisNs1838.matrix_abs_le_lem_22, (matrix_linear_eq_lem_9940 g r).surjective.forall, Matrix.smul_apply, ArtinGaloisNs1838.diff_deriv_eq_lem_2] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, polynomial_rings_le_lem_1128 i j, z, z, h1 i j]

end OptimalSubvarieties.MatrixLinearNs1698
