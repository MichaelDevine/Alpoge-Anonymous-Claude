module

public import Proofs.Matrix.MatrixFinrankAlgHomEq

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace aux_sym_4249.AuxNs6263
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n] [DecidableEq n]

def aux_sym_271 (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem eq_of_linear_map_lem_6 (l : K' →ₗ[K] K) (a : K') (w : W) : aux_sym_271 l (a ⊗ₜ[K] w) = l a • w := by simp [aux_sym_271]

theorem aux_eq_lem_9751 (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    aux_sym_271 l (c • y) = aux_sym_271 (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y with
  | add y z hy hz => simp [hy, hz]
  | tmul a w => simp [TensorProduct.smul_tmul']

def aux_sym_62 (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F) (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def aux_sym_198 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K := b.coord l ∘ₗ π.restrictScalars K

def aux_sym_2932 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => aux_sym_271 (aux_sym_198 b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem aux_lem_21320 (l : n) (a : K') : aux_sym_198 b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem aux_lem_18421 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i
  simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem aux_eq_zero_lem_450 : inj K' b (0 : ι × n → W) = 0 := by
  funext i
  simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_6036 (y y' : ι → K' ⊗[K] W) : aux_sym_2932 b π (y + y') = aux_sym_2932 b π y + aux_sym_2932 b π y' := by
  funext p
  simp [aux_sym_2932]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_zero_lem_1301 : aux_sym_2932 b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p
  simp [aux_sym_2932]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem alg_hom_sum_eq_lem_3 (x : ι × n → W) : inj K' b x = ∑ l, algebraMap F K' (b l) • aux_sym_62 (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, aux_sym_62, TensorProduct.smul_tmul', Algebra.smul_def]

def matrixDef_107 (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem alg_hom_eq_lem_368 [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    aux_sym_47 (K' ⊗[K] W) ((matrixDef_107 b ι).map (algebraMap F K')) (aux_sym_62 K' x) = inj K' b x := by
  funext i
  simp [aux_sym_9294, matrixDef_107, aux_sym_62, inj, Fintype.sum_prod_type, apply_ite (algebraMap F K'), TensorProduct.smul_tmul',
    Algebra.smul_def]

omit [DecidableEq n] in
theorem alg_hom_sum_eq_lem_10 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem alg_hom_eq_of_matrix_lem_21 [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (aux_sym_47 W (matrixDef_203 b t) x) = aux_sym_47 (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, aux_sym_9294, eq_of_matrix_lem_381, TensorProduct.tmul_sum, Fintype.sum_prod_type, Matrix.map_apply,
    Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, ← alg_hom_sum_eq_lem_10 b (t k _ * _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem alg_hom_sum_lem_9 (s : F) (y : K' ⊗[K] W) (l : n) :
    aux_sym_271 (aux_sym_198 b π l) (algebraMap F K' s • y) = ∑ m, Algebra.leftMulMatrix b s l m • aux_sym_271 (aux_sym_198 b π m) y := by
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz, Finset.sum_add_distrib]
  | tmul a w =>
    simp only [TensorProduct.smul_tmul', eq_of_linear_map_lem_6, aux_lem_21320, algebraMap_smul, map_smul, smul_smul,
      ← Finset.sum_smul, smul_eq_mul]
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    rfl

theorem alg_hom_eq_of_matrix_lem_9 [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    aux_sym_2932 b π (aux_sym_47 (K' ⊗[K] W) (t.map (algebraMap F K')) y) = aux_sym_47 W (matrixDef_203 b t) (aux_sym_2932 b π y) := by
  funext p
  simp only [aux_sym_2932, aux_sym_9294, map_sum, Matrix.map_apply, alg_hom_sum_lem_9, matrixDef_203, Matrix.of_apply,
    Fintype.sum_prod_type]

theorem aux_eq_lem_16561 (h : π 1 = 1) (x : ι × n → W) : aux_sym_2932 b π (inj K' b x) = x := by
  funext p
  have e : ∀ s : F, π (algebraMap F K' s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_one]
  simp [aux_sym_2932, inj, e, Finsupp.single_apply]

theorem linear_map_eq_lem_33 (F K' : Type) [Field F] [Field K'] [Algebra F K'] : ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K') ≠ 0)

omit [DecidableEq n] in
theorem alg_hom_eventually_eq_lem_2 {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) : ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] aux_sym_271 (aux_sym_198 b (c.coord j) l) y = y := by
  induction y with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s e e'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, e, e']
  | tmul a w =>
    filter_upwards [eventually_ge_atTop (c.repr a).support] with s hs
    simp only [eq_of_linear_map_lem_6, aux_lem_21320, alg_hom_sum_eq_lem_10, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    conv_rhs => rw [← c.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    simp [Algebra.smul_def, mul_comm]

omit [DecidableEq n] in
theorem mem_of_submodule_linear_map_lem [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (aux_sym_2932 b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => alg_hom_eventually_eq_lem_2 b c (y i)).exists
  have e : ∑ j ∈ s, c j • inj K' b (aux_sym_2932 b (c.coord j) y) = y := funext fun i => by
    rw [← hs i, Finset.sum_apply]
    rfl
  rw [← e]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)

end aux_sym_4249.AuxNs6263
