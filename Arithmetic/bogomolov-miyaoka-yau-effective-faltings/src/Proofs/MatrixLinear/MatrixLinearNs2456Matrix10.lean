import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.MatrixLinearNs2456

open AbcStatement Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966

variable {X : ComplexAnalyticNs64} (A : PolynomialRingsNs1428 X)

def matrixDef_10 (X : ComplexAnalyticNs64) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem matrix_linear_eq_lem_3240 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    matrixDef_10 X k f I (Fin.castAdd X.s k) = f := by
  simp [matrixDef_10]

theorem matrix_linear_eq_lem_10142 {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    matrixDef_10 X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [matrixDef_10, h]

@[simp] theorem matrix_linear_eq_lem_2368 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    matrixDef_10 X k f I (Fin.natAdd X.m b) = I b := by
  simp [matrixDef_10]

theorem polynomial_rings_eq_zero_lem_336 (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.deriv_sum_eq_of_coeff_lem r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [artinGaloisDef_50, ComplexAnalyticNs64.y] using A.dual r (Fin.castAdd X.s i)

theorem matrix_linear_eq_lem_7308 (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.deriv_sum_eq_of_coeff_lem r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [artinGaloisDef_50] using A.dual r (finSumFinEquiv i)

include A in
theorem matrix_linear_eq_zero_lem_272 (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, polynomial_rings_eq_zero_lem_336, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def matrixDef_104 (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.deriv_sum_eq_of_coeff_lem r (u i) / u i)

def IsMatrixDetMemPred6 (X : ComplexAnalyticNs64) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem det_eq_lem_54 {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.deriv_sum_eq_of_coeff_lem r (u i) / u i ∈ X.z.A) :
    X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) u) = (matrixDef_104 A u).det := by
  unfold abelianHeightsDef_608
  rw [CoreArithmeticNs1714.det_mem_of_matrix_lem_30 X.z (Matrix.of fun r i => A.deriv_sum_eq_of_coeff_lem r (u i) / u i) fun r i => hu r i]
  rfl

theorem det_eq_lem_220 {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (abelianHeightsDef_608 X.D I) = (IsMatrixDetMemPred6 X I).det := by
  unfold abelianHeightsDef_608
  rw [CoreArithmeticNs1714.det_mem_of_matrix_lem_30 X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem det_sum_prod_mem_lem (hS : CoreArithmeticNs110) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.deriv_sum_eq_of_coeff_lem (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (matrixDef_104 A (matrixDef_10 X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (IsMatrixDetMemPred6 X I).det *
      (X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, matrixDef_104 A (matrixDef_10 X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [matrixDef_104, Matrix.of_apply, matrix_linear_eq_lem_10142 hi, polynomial_rings_eq_zero_lem_336]
    split_ifs <;> simp [CoreArithmeticNs1714.artin_galois_eq_zero_lem_6]
  have h2 : ∀ b, matrixDef_104 A (matrixDef_10 X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * matrixDef_104 A (matrixDef_10 X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [matrixDef_104, ComplexAnalyticNs64.row, A.vertical] using hc b
  have hsub : (matrixDef_104 A (matrixDef_10 X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = IsMatrixDetMemPred6 X I := by
    ext a b
    simp [matrixDef_104, IsMatrixDetMemPred6, ComplexAnalyticNs64.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [matrixDef_104, ComplexAnalyticNs64.row, A.vertical]

include A in
theorem matrix_linear_eq_zero_lem_234 (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (core_arithmetic_eq_lem_15176 : v b = X.c (X.j i)) :
    abelianHeightsDef_608 X.D v = 0 := by
  unfold abelianHeightsDef_608
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_272 A]

theorem matrix_ne_zero_lem_16 (hT : ∀ b, X.T b ≠ 0) : abelianHeightsDef_608 X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold abelianHeightsDef_608
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end Arithmetic2.MatrixLinearNs136.MatrixLinearNs2456
