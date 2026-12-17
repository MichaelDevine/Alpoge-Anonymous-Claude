module

public import Proofs.Matrix.MatrixSubmoduleAlgHom5

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace aux_sym_4249.AuxNs6263
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n]
  [DecidableEq n]

def aux_sym_271 (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem eq_of_linear_map_lem_6 (l : K' →ₗ[K] K) (a : K') (w : W) : aux_sym_271 l (a ⊗ₜ[K] w) = l a • w := by
  simp [aux_sym_271]

theorem aux_eq_lem_9751 (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    aux_sym_271 l (c • y) = aux_sym_271 (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => simp [TensorProduct.smul_tmul']
  | add y y' hy hy' => simp [smul_add, hy, hy']

def aux_sym_62 (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F)
    (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def aux_sym_198 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K :=
  b.coord l ∘ₗ π.restrictScalars K

def aux_sym_2932 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => aux_sym_271 (aux_sym_198 b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem aux_lem_21320 (l : n) (a : K') : aux_sym_198 b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem aux_lem_18421 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i; simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem aux_eq_zero_lem_450 : inj K' b (0 : ι × n → W) = 0 := by
  funext i; simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_6036 (y y' : ι → K' ⊗[K] W) : aux_sym_2932 b π (y + y') = aux_sym_2932 b π y + aux_sym_2932 b π y' := by
  funext p; simp [aux_sym_2932]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_zero_lem_1301 : aux_sym_2932 b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p; simp [aux_sym_2932]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem alg_hom_sum_eq_lem_3 (x : ι × n → W) :
    inj K' b x = ∑ l, algebraMap F K' (b l) • aux_sym_62 (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, aux_sym_62, Finset.sum_apply, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

def matrixDef_107 (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem alg_hom_eq_lem_368 [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    aux_sym_47 (K' ⊗[K] W) ((matrixDef_107 b ι).map (algebraMap F K')) (aux_sym_62 K' x) = inj K' b x := by
  funext i
  simp [aux_sym_9294, inj, aux_sym_62, matrixDef_107, Fintype.sum_prod_type, apply_ite, ite_smul,
    TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

omit [DecidableEq n] in
theorem alg_hom_sum_eq_lem_10 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
    IsScalarTower.algebraMap_apply K F K']

theorem alg_hom_eq_of_matrix_lem_21 [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (aux_sym_47 W (matrixDef_203 b t) x) = aux_sym_47 (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, aux_sym_9294, TensorProduct.tmul_sum, Matrix.map_apply, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [eq_of_matrix_lem_381, alg_hom_sum_eq_lem_10, Fintype.sum_prod_type]

theorem alg_hom_sum_lem_9 (s : F) (y : K' ⊗[K] W) (l : n) :
    aux_sym_271 (aux_sym_198 b π l) (algebraMap F K' s • y) =
      ∑ m, Algebra.leftMulMatrix b s l m • aux_sym_271 (aux_sym_198 b π m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    simp [TensorProduct.smul_tmul', ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct,
      Finset.sum_smul, smul_smul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy', Finset.sum_add_distrib]

theorem alg_hom_eq_of_matrix_lem_9 [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    aux_sym_2932 b π (aux_sym_47 (K' ⊗[K] W) (t.map (algebraMap F K')) y) = aux_sym_47 W (matrixDef_203 b t) (aux_sym_2932 b π y) := by
  funext p
  simp only [aux_sym_2932, aux_sym_9294, map_sum, Matrix.map_apply, alg_hom_sum_lem_9, Fintype.sum_prod_type]
  rfl

theorem aux_eq_lem_16561 (h : π 1 = 1) (x : ι × n → W) : aux_sym_2932 b π (inj K' b x) = x := by
  funext p
  simp [aux_sym_2932, inj, Algebra.algebraMap_eq_smul_one, h, Finsupp.single_apply]

theorem linear_map_eq_lem_33 (F K' : Type) [Field F] [Field K'] [Algebra F K'] :
    ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F one_ne_zero

omit [DecidableEq n] in
theorem alg_hom_eventually_eq_lem_2 {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) :
    ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] aux_sym_271 (aux_sym_198 b (c.coord j) l) y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    refine eventually_atTop.2 ⟨(c.repr a).support, fun s hs => ?_⟩
    simp only [eq_of_linear_map_lem_6, aux_lem_21320, alg_hom_sum_eq_lem_10, TensorProduct.smul_tmul', smul_eq_mul,
      ← TensorProduct.sum_tmul, Module.Basis.coord_apply]
    conv_rhs => rw [← c.linearCombination_repr a,
      Finsupp.linearCombination_apply_of_mem_supported F ((Finsupp.mem_supported F _).2 hs)]
    simp [Algebra.smul_def, mul_comm]
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with s h h'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, h, h']

omit [DecidableEq n] in
theorem mem_of_submodule_linear_map_lem [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (aux_sym_2932 b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => alg_hom_eventually_eq_lem_2 b c (y i)).exists
  convert S.sum_mem fun j (_ : j ∈ s) => S.smul_mem (c j) (h (c.coord j))
  funext i
  simpa [inj, aux_sym_2932] using (hs i).symm

end aux_sym_4249.AuxNs6263
