import Proofs.PolynomialRings.ComplexAnalyticNs108DiffOnDiff
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def polynomialRingsDef_562 (A : AbelianHeightsNs14 g R) : artinGaloisDef_1040 g × artinGaloisDef_1040 g → R := fun p => A p.1 p.2
def subsetEqualIndicator (x : artinGaloisDef_1040 g × artinGaloisDef_1040 g → R) : AbelianHeightsNs14 g R := Matrix.of fun i j => x (i, j)
theorem core_arithmetic_eq_lem_8806 (v : PlacedSiteTensor g R) (A : AbelianHeightsNs14 g R) : polynomialRingsDef_562 (matrix_linear_exists_lem_20 v A) = v *ᵥ polynomialRingsDef_562 A := rfl
theorem matrix_linear_eq_lem_12602 (v w : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (v * w) Y = matrix_linear_exists_lem_20 v (matrix_linear_exists_lem_20 w Y) :=
  congrArg subsetEqualIndicator (Matrix.mulVec_mulVec (polynomialRingsDef_562 Y) v w).symm
theorem matrix_eq_lem_530 (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (1 : PlacedSiteTensor g R) Y = Y := congrArg subsetEqualIndicator (Matrix.one_mulVec (polynomialRingsDef_562 Y))
theorem matrix_linear_eq_lem_3422 (v w : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (v - w) Y = matrix_linear_exists_lem_20 v Y - matrix_linear_exists_lem_20 w Y :=
  congrArg subsetEqualIndicator (Matrix.sub_mulVec v w (polynomialRingsDef_562 Y))
theorem abelian_heights_eq_lem_1074 (v w : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (v + w) Y = matrix_linear_exists_lem_20 v Y + matrix_linear_exists_lem_20 w Y :=
  congrArg subsetEqualIndicator (Matrix.add_mulVec v w (polynomialRingsDef_562 Y))
theorem artin_galois_eq_lem_66 (a : R) (v : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (a • v) Y = a • matrix_linear_exists_lem_20 v Y :=
  congrArg subsetEqualIndicator (Matrix.smul_mulVec a v (polynomialRingsDef_562 Y))
theorem abelian_heights_eq_zero_lem_122 (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (0 : PlacedSiteTensor g R) Y = 0 := congrArg subsetEqualIndicator (Matrix.zero_mulVec (polynomialRingsDef_562 Y))
theorem matrix_eq_lem_816 {v w : PlacedSiteTensor g R} (h : ∀ Y, matrix_linear_exists_lem_20 v Y = matrix_linear_exists_lem_20 w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg polynomialRingsDef_562 (h (subsetEqualIndicator x))
theorem matrix_linear_eq_lem_474 (a b Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [matrix_linear_exists_lem_20, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem core_arithmetic_eq_lem_22550 (x A : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (complexAnalyticDef_68 x) A = x * A - A * x := by
  rw [complexAnalyticDef_68, matrix_linear_eq_lem_3422, matrix_linear_eq_lem_474, matrix_linear_eq_lem_474]; simp
theorem core_arithmetic_eq_lem_4674 {S : Type} [CommRing S] (f : R →+* S) (v : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) :
    (matrix_linear_exists_lem_20 v Y).map f = matrix_linear_exists_lem_20 (v.map f) (Y.map f) := by
  ext i j; simp [matrix_linear_exists_lem_20]
theorem core_arithmetic_eq_lem_6818 {S : Type} [CommRing S] (f : R →+* S) (x : AbelianHeightsNs14 g R) : (complexAnalyticDef_68 x).map f = complexAnalyticDef_68 (x.map f) := by
  ext p q
  simp [complexAnalyticDef_68, kroneckerMap_apply, one_apply, apply_ite f]
def matrixDef_478 (R : Type) [CommRing R] : AbelianHeightsNs14 g R →ₗ[R] PlacedSiteTensor g R where
  toFun := complexAnalyticDef_68
  map_add' x y := matrix_eq_lem_816 fun A => by simp only [abelian_heights_eq_lem_1074, core_arithmetic_eq_lem_22550]; noncomm_ring
  map_smul' a x := matrix_eq_lem_816 fun A => by simp [artin_galois_eq_lem_66, core_arithmetic_eq_lem_22550, smul_sub]
theorem core_arithmetic_eq_lem_17614 (x y : AbelianHeightsNs14 g R) : complexAnalyticDef_68 (x - y) = complexAnalyticDef_68 x - complexAnalyticDef_68 y := (matrixDef_478 R).map_sub x y
theorem core_arithmetic_eq_lem_11768 (x y : AbelianHeightsNs14 g R) : complexAnalyticDef_68 (x + y) = complexAnalyticDef_68 x + complexAnalyticDef_68 y := (matrixDef_478 R).map_add x y
theorem core_arithmetic_eq_lem_1564 (a : R) (x : AbelianHeightsNs14 g R) : complexAnalyticDef_68 (a • x) = a • complexAnalyticDef_68 x := (matrixDef_478 R).map_smul a x
theorem core_arithmetic_eq_lem_5070 (x y : AbelianHeightsNs14 g R) : complexAnalyticDef_68 (x * y - y * x) = complexAnalyticDef_68 x * complexAnalyticDef_68 y - complexAnalyticDef_68 y * complexAnalyticDef_68 x :=
  matrix_eq_lem_816 fun A => by simp only [matrix_linear_eq_lem_3422, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550]; noncomm_ring
theorem core_arithmetic_eq_lem_20202 (a b : AbelianHeightsNs14 g R) (y : PlacedSiteTensor g R) : complexAnalyticDef_62 a b y = complexAnalyticDef_68 a * y - y * complexAnalyticDef_68 b := rfl
theorem core_arithmetic_eq_zero_lem_842 (a b a' b' : AbelianHeightsNs14 g R) : complexAnalyticDef_62 (a - a') (b - b') = complexAnalyticDef_62 a b - complexAnalyticDef_62 a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, core_arithmetic_eq_lem_20202, core_arithmetic_eq_lem_17614]; noncomm_ring
theorem core_arithmetic_eq_zero_lem_1028 (a : AbelianHeightsNs14 g R) (h : a * a = -1) : complexAnalyticDef_68 a * complexAnalyticDef_68 a * complexAnalyticDef_68 a + 4 • complexAnalyticDef_68 a = 0 :=
  matrix_eq_lem_816 fun A => by
    have : (4 • complexAnalyticDef_68 a : PlacedSiteTensor g R) = complexAnalyticDef_68 a + complexAnalyticDef_68 a + complexAnalyticDef_68 a + complexAnalyticDef_68 a := by abel
    simp only [this, abelian_heights_eq_lem_1074, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, abelian_heights_eq_zero_lem_122]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem core_arithmetic_eq_zero_lem_922 (a : AbelianHeightsNs14 g R) (h : a * a = -1) : complexAnalyticDef_62 a a * (complexAnalyticDef_62 a a ^ 2 + 4) * (complexAnalyticDef_62 a a ^ 2 + 16) = 0 := by
  have k := core_arithmetic_eq_zero_lem_1028 a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, core_arithmetic_eq_lem_20202, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize complexAnalyticDef_68 a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem matrix_eq_lem_660 (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R (γ * δ) = complexAnalyticDef_30 R γ * complexAnalyticDef_30 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_334 : complexAnalyticDef_30 R (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem core_arithmetic_eq_lem_23010 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R γ * complexAnalyticDef_30 R γ⁻¹ = 1 := by rw [← matrix_eq_lem_660, mul_inv_cancel, matrix_eq_lem_334]
theorem core_arithmetic_eq_lem_11396 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R γ⁻¹ * complexAnalyticDef_30 R γ = 1 := by rw [← matrix_eq_lem_660, inv_mul_cancel, matrix_eq_lem_334]
theorem matrix_eq_lem_544 (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 R γ)⁻¹ = complexAnalyticDef_30 R γ⁻¹ := Matrix.inv_eq_right_inv (core_arithmetic_eq_lem_23010 γ)
theorem core_arithmetic_eq_lem_6512 (γ δ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R (γ * δ) x = complexAnalyticDef_136 R γ (complexAnalyticDef_136 R δ x) := by
  simp only [complexAnalyticDef_136, _root_.mul_inv_rev, matrix_eq_lem_660, mul_assoc]
theorem core_arithmetic_eq_lem_23376 (x : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R (1 : IsMultiplicativeSpectrumPoint g) x = x := by simp [complexAnalyticDef_136, matrix_eq_lem_334]
theorem core_arithmetic_eq_lem_13320 (γ : IsMultiplicativeSpectrumPoint g) (x y : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R γ (x * y) = complexAnalyticDef_136 R γ x * complexAnalyticDef_136 R γ y := by
  have := core_arithmetic_eq_lem_11396 (R := R) γ
  simp only [complexAnalyticDef_136]
  linear_combination (norm := noncomm_ring) -(complexAnalyticDef_30 R γ * x * this * y * complexAnalyticDef_30 R γ⁻¹)
theorem core_arithmetic_eq_lem_14810 (γ : IsMultiplicativeSpectrumPoint g) (x y : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R γ (x - y) = complexAnalyticDef_136 R γ x - complexAnalyticDef_136 R γ y := by
  simp only [complexAnalyticDef_136]; noncomm_ring
theorem core_arithmetic_eq_lem_15126 (γ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R γ (complexAnalyticDef_136 R γ⁻¹ x) = x := by rw [← core_arithmetic_eq_lem_6512, mul_inv_cancel, core_arithmetic_eq_lem_23376]
theorem core_arithmetic_eq_lem_5390 (γ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g R) : complexAnalyticDef_136 R γ⁻¹ (complexAnalyticDef_136 R γ x) = x := by rw [← core_arithmetic_eq_lem_6512, inv_mul_cancel, core_arithmetic_eq_lem_23376]
theorem core_arithmetic_eq_lem_4806 (γ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 ((complexAnalyticDef_70 γ).map (Int.cast : ℤ → R)) A = complexAnalyticDef_136 R γ A := by
  have : (complexAnalyticDef_70 γ).map (Int.cast : ℤ → R) = complexAnalyticDef_30 R γ ⊗ₖ (complexAnalyticDef_30 R γ⁻¹)ᵀ := by
    ext p q; simp [complexAnalyticDef_70, complexAnalyticDef_30, kroneckerMap_apply]
  rw [this, matrix_linear_eq_lem_474, transpose_transpose]; rfl
theorem core_arithmetic_eq_lem_21888 (γ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g R) :
    (complexAnalyticDef_70 γ).map (Int.cast : ℤ → R) * complexAnalyticDef_68 A = complexAnalyticDef_68 (complexAnalyticDef_136 R γ A) * (complexAnalyticDef_70 γ).map (Int.cast : ℤ → R) :=
  matrix_eq_lem_816 fun Y => by simp only [matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, core_arithmetic_eq_lem_4806, core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_13320]
theorem core_arithmetic_eq_lem_11582 (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 R γ)ᵀ * J (Fin g) R * complexAnalyticDef_30 R γ = J (Fin g) R := by
  have h := congrArg (fun M : AbelianHeightsNs14 g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have matrix_eq_zero_lem_168 : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [matrix_eq_zero_lem_168] at h; exact h
theorem core_arithmetic_eq_lem_24092 (γ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g R) (h : PolynomialRingsNs660 x) : PolynomialRingsNs660 (complexAnalyticDef_136 R γ x) := by
  have h1 := core_arithmetic_eq_lem_11582 (R := R) γ
  have h2 := core_arithmetic_eq_lem_23010 (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [PolynomialRingsNs660, complexAnalyticDef_136, transpose_mul] at h ⊢
  generalize complexAnalyticDef_30 R γ⁻¹ = b at *
  generalize complexAnalyticDef_30 R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem core_arithmetic_eq_lem_6976 {x y : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 x) (k : PolynomialRingsNs660 y) : PolynomialRingsNs660 (x - y) := by
  simp only [PolynomialRingsNs660, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem core_arithmetic_eq_lem_994 (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_70 (γ * δ) = complexAnalyticDef_70 γ * complexAnalyticDef_70 δ := by
  simp only [complexAnalyticDef_70, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem core_arithmetic_eq_lem_13604 : complexAnalyticDef_70 (1 : IsMultiplicativeSpectrumPoint g) = 1 := by simp [complexAnalyticDef_70]
theorem core_arithmetic_eq_lem_20484 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_70 γ * complexAnalyticDef_70 γ⁻¹ = 1 := by rw [← core_arithmetic_eq_lem_994, mul_inv_cancel, core_arithmetic_eq_lem_13604]
theorem core_arithmetic_eq_lem_3142 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_70 γ⁻¹ * complexAnalyticDef_70 γ = 1 := by rw [← core_arithmetic_eq_lem_994, inv_mul_cancel, core_arithmetic_eq_lem_13604]
theorem core_arithmetic_eq_lem_23946 (γ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g ℤ) : matrix_linear_exists_lem_20 (complexAnalyticDef_70 γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [complexAnalyticDef_70, matrix_linear_eq_lem_474, transpose_transpose]
theorem core_arithmetic_eq_lem_19022 (γ : IsMultiplicativeSpectrumPoint g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem core_arithmetic_eq_lem_15762 (γ : IsMultiplicativeSpectrumPoint g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem core_arithmetic_eq_lem_7434 (γ : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g ℤ) : complexAnalyticDef_70 γ * complexAnalyticDef_68 x * complexAnalyticDef_70 γ⁻¹ = complexAnalyticDef_68 (γ.1 * x * (γ⁻¹).1) :=
  matrix_eq_lem_816 fun A => by
    have h := core_arithmetic_eq_lem_19022 γ
    simp only [matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, core_arithmetic_eq_lem_23946, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section val_iff_lem_160
variable {m n k : Type} {l : ℕ}
theorem matrix_eq_lem_2762 [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : CoreArithmeticNs1746 l y) : CoreArithmeticNs1746 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem matrix_eq_lem_998 [Fintype n] {x : Matrix m n ℤ} (h : CoreArithmeticNs1746 l x) (y : Matrix n k ℤ) : CoreArithmeticNs1746 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem matrix_eq_lem_1552 {x y : Matrix m n ℤ} (h : CoreArithmeticNs1746 l x) (h' : CoreArithmeticNs1746 l y) : CoreArithmeticNs1746 l (x + y) := fun a b => (h a b).add (h' a b)
theorem abelian_heights_eq_lem_1484 {x y : Matrix m n ℤ} (h : CoreArithmeticNs1746 l x) (h' : CoreArithmeticNs1746 l y) : CoreArithmeticNs1746 l (x - y) := fun a b => (h a b).sub (h' a b)
theorem core_arithmetic_eq_of_matrix_lem_830 {x : Matrix m n ℤ} (h : CoreArithmeticNs1746 l x) : CoreArithmeticNs1746 l (-x) := fun a b => (h a b).neg_right
end val_iff_lem_160
theorem core_arithmetic_eq_lem_13444 {N : ℕ} (γ : IsMultiplicativeSpectrumPoint g) (h : TensorLiouvilleNs68 N γ.1 1) : TensorLiouvilleNs68 N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, core_arithmetic_eq_lem_15762]; simp
  have h2 : CoreArithmeticNs1746 N ((γ⁻¹).1 - 1) := this ▸ core_arithmetic_eq_of_matrix_lem_830 (matrix_eq_lem_2762 _ h)
  exact h2
theorem core_arithmetic_eq_lem_3564 (γ : IsMultiplicativeSpectrumPoint g) (h : TensorLiouvilleNs68 4 γ.1 1) : CoreArithmeticNs1746 4 (complexAnalyticDef_70 γ - 1) := by
  intro p q
  have e : (complexAnalyticDef_70 γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : AbelianHeightsNs14 g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [complexAnalyticDef_70, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((core_arithmetic_eq_lem_13444 γ h _ _).mul_left _)
theorem matrix_eq_lem_284 (x y : PlacedSiteTensor g ℤ) : submoduleDef_244 (x * y) = submoduleDef_244 x * submoduleDef_244 y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem core_arithmetic_eq_lem_23364 (x y : PlacedSiteTensor g ℤ) : submoduleDef_244 (x - y) = submoduleDef_244 x - submoduleDef_244 y := by ext; simp [submoduleDef_244]
theorem matrix_eq_lem_2916 : submoduleDef_244 (1 : PlacedSiteTensor g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem core_arithmetic_eq_lem_9436 (x : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, combinatoricsGraphDef_32]
theorem core_arithmetic_eq_lem_24410 (x : AbelianHeightsNs14 g ℤ) : submoduleDef_244 (complexAnalyticDef_68 x) = complexAnalyticDef_68 (x.map (Int.cast : ℤ → ℝ)) := core_arithmetic_eq_lem_6818 (Int.castRingHom ℝ) x
theorem core_arithmetic_eq_lem_17066 (γ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g ℝ) : submoduleDef_244 (complexAnalyticDef_70 γ) * complexAnalyticDef_68 A = complexAnalyticDef_68 (complexAnalyticDef_136 ℝ γ A) * submoduleDef_244 (complexAnalyticDef_70 γ) := core_arithmetic_eq_lem_21888 γ A
theorem core_arithmetic_eq_lem_16228 (γ : IsMultiplicativeSpectrumPoint g) : submoduleDef_244 (complexAnalyticDef_70 γ) * submoduleDef_244 (complexAnalyticDef_70 γ⁻¹) = 1 := by rw [← matrix_eq_lem_284, core_arithmetic_eq_lem_20484, matrix_eq_lem_2916]
theorem core_arithmetic_eq_lem_7070 (γ : IsMultiplicativeSpectrumPoint g) : submoduleDef_244 (complexAnalyticDef_70 γ⁻¹) * submoduleDef_244 (complexAnalyticDef_70 γ) = 1 := by rw [← matrix_eq_lem_284, core_arithmetic_eq_lem_3142, matrix_eq_lem_2916]
theorem core_arithmetic_eq_lem_4906 (γ δ : IsMultiplicativeSpectrumPoint g) (a b : AbelianHeightsNs14 g ℝ) (y : PlacedSiteTensor g ℝ) : complexAnalyticDef_62 (complexAnalyticDef_136 ℝ γ a) (complexAnalyticDef_136 ℝ δ b) (submoduleDef_244 (complexAnalyticDef_70 γ) * y * submoduleDef_244 (complexAnalyticDef_70 δ⁻¹)) =
    submoduleDef_244 (complexAnalyticDef_70 γ) * complexAnalyticDef_62 a b y * submoduleDef_244 (complexAnalyticDef_70 δ⁻¹) := by
  have h1 := core_arithmetic_eq_lem_17066 γ a
  have h2 := core_arithmetic_eq_lem_17066 δ⁻¹ (complexAnalyticDef_136 ℝ δ b)
  rw [core_arithmetic_eq_lem_5390] at h2
  simp only [core_arithmetic_eq_lem_20202]
  linear_combination (norm := noncomm_ring) -(h1 * y * submoduleDef_244 (complexAnalyticDef_70 δ⁻¹)) - submoduleDef_244 (complexAnalyticDef_70 γ) * y * h2
theorem matrix_linear_eq_lem_13876 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g ∧ artinGaloisDef_132 (arithmeticAction γ.1 τ) = complexAnalyticDef_136 ℝ γ (artinGaloisDef_132 τ) := by
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := sqrtNormIntegralDef g
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (polynomial_rings_le_lem_1128 _ (a2 γ).1).2 τ h
  rw [a1, polynomial_rings_eq_lem_4406, core_arithmetic_eq_lem_9436]
  exact ⟨mvpoly_poly_eq_lem_1986, congrArg (fun z => complexAnalyticDef_30 ℝ γ * artinGaloisDef_132 τ * z) (matrix_eq_lem_544 γ)⟩

theorem matrix_le_lem_16 : IsMatrixLinearEqPred1402 := fun _ => ⟨core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_13604, core_arithmetic_eq_lem_3564, fun x => by rw [core_arithmetic_eq_lem_24410, core_arithmetic_eq_lem_9436],
  fun x => core_arithmetic_eq_lem_6818 ofRealHom x, fun R _ => ⟨matrix_linear_eq_lem_12602, fun _ _ => matrix_eq_lem_816, core_arithmetic_eq_lem_22550,
    fun γ A => ⟨core_arithmetic_eq_lem_4806 γ A, core_arithmetic_eq_lem_21888 γ A⟩, ⟨matrixDef_478 R, fun _ => rfl⟩, core_arithmetic_eq_lem_5070, core_arithmetic_eq_zero_lem_922⟩⟩

section IsMvpolyPolyCardExistsPred10
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem artin_galois_le_lem_50 {x : Matrix m n R} (h : AbelianHeightsNs314 a x) (hab : a ≤ b) : AbelianHeightsNs314 b x := fun i j => (h i j).trans hab
theorem norm_le_lem_362 [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : AbelianHeightsNs314 a x) (h' : AbelianHeightsNs314 b y) :
    AbelianHeightsNs314 (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem artin_galois_le_lem_500 {x y : Matrix m n R} (h : AbelianHeightsNs314 a x) (h' : AbelianHeightsNs314 b y) : AbelianHeightsNs314 (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem matrix_eq_lem_338 {x y : Matrix m n R} (h : AbelianHeightsNs314 a x) (h' : AbelianHeightsNs314 b y) : AbelianHeightsNs314 (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem matrix_eq_lem_1328 {x : Matrix m n R} (h : AbelianHeightsNs314 a x) : AbelianHeightsNs314 a (-x) := fun i j => by simpa using h i j
theorem matrix_eq_lem_958 {x : Matrix m n R} (h : AbelianHeightsNs314 a x) : AbelianHeightsNs314 a xᵀ := fun i j => h j i
theorem matrix_lt_lem_32 [DecidableEq n] [NormOneClass R] : AbelianHeightsNs314 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem matrix_iff_lem_122 {x : Matrix m m R} {y : Matrix n n R} (h : AbelianHeightsNs314 a x) (h' : AbelianHeightsNs314 b y) : AbelianHeightsNs314 (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem matrix_iff_lem_2 {x : Matrix m n ℤ} : AbelianHeightsNs314 a (x.map (Int.cast : ℤ → ℝ)) ↔ AbelianHeightsNs314 a x := by
  simp only [AbelianHeightsNs314, map_apply, Int.norm_cast_real]
theorem core_arithmetic_iff_of_matrix_lem_22 {x : Matrix m n ℝ} : AbelianHeightsNs314 a (x.map ofReal) ↔ AbelianHeightsNs314 a x := by
  simp only [AbelianHeightsNs314, map_apply, Complex.norm_real]
end IsMvpolyPolyCardExistsPred10
theorem core_arithmetic_prop_lem_3442 {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : AbelianHeightsNs14 g R} (h : AbelianHeightsNs314 a x) :
    AbelianHeightsNs314 (2 * a) (complexAnalyticDef_68 x) := artin_galois_le_lem_50 (matrix_eq_lem_338 (matrix_iff_lem_122 h matrix_lt_lem_32) (matrix_iff_lem_122 matrix_lt_lem_32 (matrix_eq_lem_958 h))) (by linarith)
theorem core_arithmetic_le_lem_288 (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end MatrixLinearNs2372.ComplexAnalyticNs108.G
