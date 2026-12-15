module

public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2BlocksMatrixEq2208

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n]
  [DecidableEq n]

def artinGaloisDef_50 (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem matrix_linear_eq_lem_530 (l : K' →ₗ[K] K) (a : K') (w : W) : artinGaloisDef_50 l (a ⊗ₜ[K] w) = l a • w := by
  simp [artinGaloisDef_50]

theorem matrix_linear_eq_lem_8292 (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    artinGaloisDef_50 l (c • y) = artinGaloisDef_50 (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => simp [TensorProduct.smul_tmul']
  | add y y' hy hy' => simp [smul_add, hy, hy']

def mvpoly_poly_eq_lem (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F)
    (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def sum_eq_lem_32 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K :=
  b.coord l ∘ₗ π.restrictScalars K

def complex_analytic_eq_lem_252 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => artinGaloisDef_50 (sum_eq_lem_32 b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem matrix_linear_eq_lem_9032 (l : n) (a : K') : sum_eq_lem_32 b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem matrix_linear_eq_zero_lem_930 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i; simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem matrix_linear_eq_zero_lem_304 : inj K' b (0 : ι × n → W) = 0 := by
  funext i; simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_zero_lem_616 (y y' : ι → K' ⊗[K] W) : complex_analytic_eq_lem_252 b π (y + y') = complex_analytic_eq_lem_252 b π y + complex_analytic_eq_lem_252 b π y' := by
  funext p; simp [complex_analytic_eq_lem_252]

omit [Fintype n] [DecidableEq n] in
theorem sum_eq_zero_lem_166 : complex_analytic_eq_lem_252 b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p; simp [complex_analytic_eq_lem_252]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem matrix_sum_eq_lem_96 (x : ι × n → W) :
    inj K' b x = ∑ l, algebraMap F K' (b l) • mvpoly_poly_eq_lem (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, mvpoly_poly_eq_lem, Finset.sum_apply, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

def matrixDef_292 (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem matrix_linear_eq_lem_12462 [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    arithmeticAction (K' ⊗[K] W) ((matrixDef_292 b ι).map (algebraMap F K')) (mvpoly_poly_eq_lem K' x) = inj K' b x := by
  funext i
  simp [matrix_sum_iff_lem_12, inj, mvpoly_poly_eq_lem, matrixDef_292, Fintype.sum_prod_type, apply_ite, ite_smul,
    TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

omit [DecidableEq n] in
theorem sum_eq_lem_2552 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
    IsScalarTower.algebraMap_apply K F K']

theorem matrix_linear_eq_of_matrix_lem_972 [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (arithmeticAction W (matrixMatrixDef_180 b t) x) = arithmeticAction (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, matrix_sum_iff_lem_12, TensorProduct.tmul_sum, Matrix.map_apply, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [core_arithmetic_eq_of_matrix_lem_384, sum_eq_lem_2552, Fintype.sum_prod_type]

theorem matrix_sum_eq_lem_188 (s : F) (y : K' ⊗[K] W) (l : n) :
    artinGaloisDef_50 (sum_eq_lem_32 b π l) (algebraMap F K' s • y) =
      ∑ m, Algebra.leftMulMatrix b s l m • artinGaloisDef_50 (sum_eq_lem_32 b π m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    simp [TensorProduct.smul_tmul', ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct,
      Finset.sum_smul, smul_smul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy', Finset.sum_add_distrib]

theorem matrix_linear_eq_of_matrix_lem_344 [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    complex_analytic_eq_lem_252 b π (arithmeticAction (K' ⊗[K] W) (t.map (algebraMap F K')) y) = arithmeticAction W (matrixMatrixDef_180 b t) (complex_analytic_eq_lem_252 b π y) := by
  funext p
  simp only [complex_analytic_eq_lem_252, matrix_sum_iff_lem_12, map_sum, Matrix.map_apply, matrix_sum_eq_lem_188, Fintype.sum_prod_type]
  rfl

theorem matrix_linear_eq_lem_14074 (h : π 1 = 1) (x : ι × n → W) : complex_analytic_eq_lem_252 b π (inj K' b x) = x := by
  funext p
  simp [complex_analytic_eq_lem_252, inj, Algebra.algebraMap_eq_smul_one, h, Finsupp.single_apply]

theorem sum_eventually_lem_16 (F K' : Type) [Field F] [Field K'] [Algebra F K'] :
    ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F one_ne_zero

omit [DecidableEq n] in
theorem sum_mem_lem_818 {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) :
    ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] artinGaloisDef_50 (sum_eq_lem_32 b (c.coord j) l) y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    refine eventually_atTop.2 ⟨(c.repr a).support, fun s hs => ?_⟩
    simp only [matrix_linear_eq_lem_530, matrix_linear_eq_lem_9032, sum_eq_lem_2552, TensorProduct.smul_tmul', smul_eq_mul,
      ← TensorProduct.sum_tmul, Module.Basis.coord_apply]
    conv_rhs => rw [← c.linearCombination_repr a,
      Finsupp.linearCombination_apply_of_mem_supported F ((Finsupp.mem_supported F _).2 hs)]
    simp [Algebra.smul_def, mul_comm]
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with s h h'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, h, h']

omit [DecidableEq n] in
theorem matrix_linear_mem_of_submodule_lem_12 [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (complex_analytic_eq_lem_252 b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => sum_mem_lem_818 b c (y i)).exists
  convert S.sum_mem fun j (_ : j ∈ s) => S.smul_mem (c j) (h (c.coord j))
  funext i
  simpa [inj, complex_analytic_eq_lem_252] using (hs i).symm

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
