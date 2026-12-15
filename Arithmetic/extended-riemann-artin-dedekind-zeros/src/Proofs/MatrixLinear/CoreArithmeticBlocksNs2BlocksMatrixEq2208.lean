module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem matrix_eq_lem_2208 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      arithmeticAction W t fun i => x (i, j) := by
  funext k
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem polynomial_rings_eq_lem_584 {M : CoreArithmeticNs170.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.coreArithmeticDef_34 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.coreArithmeticDef_34 fun j => (A j).map t := by
  ext y
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_6]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (matrix_eq_lem_2208 t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (matrix_eq_lem_2208 t _ j) k).trans (congrFun (hxy j) k)⟩

theorem core_arithmetic_eq_of_matrix_lem_536 {M : CoreArithmeticNs170.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.coreArithmeticDef_34 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.coreArithmeticDef_34 fun _ : J' => A := by
  refine matrix_iff_lem_18.2 fun x hx => matrix_linear_iff_of_matrix_lem.2 (matrix_linear_iff_lem_6.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (matrix_linear_iff_lem_6.1 hx j) using 1
  funext k
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem core_arithmetic_eq_of_matrix_lem_324 {M : CoreArithmeticNs170.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.coreArithmeticDef_34 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.coreArithmeticDef_34 fun _ : J' => A := by
  refine le_antisymm (core_arithmetic_eq_of_matrix_lem_536 P A) ?_
  have := matrix_le_lem_6 ((1 : Matrix ι ι R) ⊗ₖ P) (core_arithmetic_eq_of_matrix_lem_536 Q A)
  rwa [matrix_eq_lem_46, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.matrix_eq_lem] at this

omit [Fintype κ] [Fintype J] in
theorem matrix_eq_lem_760 (f : κ → ι) (t : Matrix ι J R) : IsCoreArithmeticExistsPred526 R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [IsCoreArithmeticExistsPred526]

omit [Fintype ι] [Fintype J] in
theorem matrix_eq_lem_698 (t : Matrix J κ R) (e : κ ≃ ι) : t * IsCoreArithmeticExistsPred526 R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [IsCoreArithmeticExistsPred526, Equiv.eq_symm_apply, eq_comm]

theorem core_arithmetic_eq_of_matrix_lem_612 {M : ConvexMeasureNs826.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : matrixLinearDef_900 (A.map t : M.Sub κ) = matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 h, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

theorem core_arithmetic_eq_lem_16454 {M : ConvexMeasureNs826.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    matrixLinearDef_900 (A.map (IsCoreArithmeticExistsPred526 R e) : M.Sub κ) = matrixLinearDef_900 A := by
  classical
  exact core_arithmetic_eq_of_matrix_lem_612 (s := IsCoreArithmeticExistsPred526 R e.symm) (by rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem matrix_linear_eq_lem_13854 (B : J → J' → M.Sub ι) :
    (Sub.coreArithmeticDef_34 fun p : J' × J => B p.2 p.1).map (IsCoreArithmeticExistsPred526 R (Equiv.prodAssoc ι J' J)) =
      Sub.coreArithmeticDef_34 fun j => Sub.coreArithmeticDef_34 fun j' => B j j' := by
  ext y
  simp only [matrix_linear_iff_lem_948, matrix_linear_iff_lem_6]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section MatrixLinearNs2330
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def matrixMatrixDef_180 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem core_arithmetic_eq_of_matrix_lem_384 (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    matrixMatrixDef_180 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [matrixMatrixDef_180, Algebra.leftMulMatrix_eq_repr_mul]

theorem core_arithmetic_eq_of_matrix_lem_104 (b : Module.Basis n K F) (t : Matrix κ ι K) :
    matrixMatrixDef_180 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [core_arithmetic_eq_of_matrix_lem_384, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : ConvexMeasureNs826.{u} K}

theorem matrix_eq_lem_1858 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    matrixMatrixDef_180 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * matrixMatrixDef_180 c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [matrixMatrixDef_180, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem core_arithmetic_prop_of_matrix_lem_38 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : m => A).map (matrixMatrixDef_180 c t)) =
      matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : m' => A).map (matrixMatrixDef_180 c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [matrix_eq_lem_1858 c c' t, ← matrix_eq_lem_46, ← matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem_324 h₁,
    core_arithmetic_eq_of_matrix_lem_612 (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem core_arithmetic_prop_of_matrix_lem_26 [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n × m => A).map (matrixMatrixDef_180 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n => A).map (matrixMatrixDef_180 b t)) := by
  have h_eq_hyp_8270 : matrixMatrixDef_180 (b.smulTower d) (t.map (algebraMap F E)) =
      IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => matrixMatrixDef_180 b t) *
        IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc ι n m) := by
    rw [matrix_eq_lem_760, matrix_eq_lem_698]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [core_arithmetic_eq_of_matrix_lem_384, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [h_eq_hyp_8270, ← matrix_eq_lem_46, ← matrix_eq_lem_46, core_arithmetic_eq_lem_16454,
    matrix_linear_eq_lem_13854 (fun (_ : m) (_ : n) => A), polynomial_rings_eq_lem_584, card_sum_eq_lem_26]
  simp

theorem card_prop_of_matrix_lem_2 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : m => A).map (matrixMatrixDef_180 c (t.map φ))) =
      Fintype.card m * matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n => A).map (matrixMatrixDef_180 b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, core_arithmetic_prop_of_matrix_lem_38 c (b.smulTower d),
    core_arithmetic_prop_of_matrix_lem_26, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem matrix_eq_lem_2972 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.coreArithmeticDef_34 fun _ : n => Sub.coreArithmeticDef_34 U).map (matrixMatrixDef_180 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.suppSumDef (fun r => matrixMatrixDef_180 b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have h_eq_hyp_8270 : matrixMatrixDef_180 b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => matrixMatrixDef_180 b t r q.2) *
        IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc Unit ι n).symm := by
    rw [matrix_eq_lem_698]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [matrixMatrixDef_180]
  rw [h_eq_hyp_8270, ← matrix_linear_eq_lem_13854 (M := M.toCoreArithmeticNs170) fun (_ : n) => U, matrix_eq_lem_46, Matrix.mul_assoc,
    matrix_eq_lem_2946, Equiv.self_comp_symm, matrix_eq_lem_1206, Matrix.mul_one]
  exact (ConvexMeasureNs826.matrix_eq_lem_654 (matrixMatrixDef_180 b t) fun p => U p.1).symm
end MatrixLinearNs2330

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
