module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem matrix_eq_lem_2208 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = arithmeticAction W t fun i => x (i, j) := by
  funext k
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem polynomial_rings_eq_lem_584 {M : CoreArithmeticNs170.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.coreArithmeticDef_34 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.coreArithmeticDef_34 fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact matrix_linear_iff_lem_6.2 fun j => ⟨_, matrix_linear_iff_lem_6.1 hx j, (matrix_eq_lem_2208 t x j).symm⟩
  · choose x hx e using fun j => polynomial_rings_iff_lem_6.1 (matrix_linear_iff_lem_6.1 hy j)
    exact ⟨fun p => x p.2 p.1, matrix_linear_iff_lem_6.2 hx, funext fun p =>
      (congrFun (matrix_eq_lem_2208 t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem core_arithmetic_eq_of_matrix_lem_536 {M : CoreArithmeticNs170.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.coreArithmeticDef_34 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.coreArithmeticDef_34 fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine matrix_linear_iff_lem_6.2 fun j' => ?_
  have e : (fun i => arithmeticAction M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (matrix_linear_iff_lem_6.1 hx j)

theorem core_arithmetic_eq_of_matrix_lem_324 {M : CoreArithmeticNs170.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.coreArithmeticDef_34 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.coreArithmeticDef_34 fun _ : J' => A := by
  refine le_antisymm (core_arithmetic_eq_of_matrix_lem_536 P A) ?_
  rw [← Sub.matrix_eq_lem (Sub.coreArithmeticDef_34 fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← matrix_eq_lem_46]
  exact matrix_le_lem_6 _ (core_arithmetic_eq_of_matrix_lem_536 Q A)

omit [Fintype κ] [Fintype J] in
theorem matrix_eq_lem_760 (f : κ → ι) (t : Matrix ι J R) : IsCoreArithmeticExistsPred526 R f * t = t.submatrix f id := core_arithmetic_eq_of_matrix_lem_92 f t

omit [Fintype ι] [Fintype J] in
theorem matrix_eq_lem_698 (t : Matrix J κ R) (e : κ ≃ ι) : t * IsCoreArithmeticExistsPred526 R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [IsCoreArithmeticExistsPred526]
  · simp [IsCoreArithmeticExistsPred526, ← e.symm_apply_eq, h.symm]

theorem core_arithmetic_eq_of_matrix_lem_612 {M : ConvexMeasureNs826.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : matrixLinearDef_900 (A.map t : M.Sub κ) = matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A, core_arithmetic_eq_of_matrix_lem_10 h, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

theorem core_arithmetic_eq_lem_16454 {M : ConvexMeasureNs826.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : matrixLinearDef_900 (A.map (IsCoreArithmeticExistsPred526 R e) : M.Sub κ) = matrixLinearDef_900 A := by
  classical
  refine core_arithmetic_eq_of_matrix_lem_612 (s := IsCoreArithmeticExistsPred526 R e.symm) ?_ A
  rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]
end Blocks

section MatrixLinearNs2330
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def matrixMatrixDef_180 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem core_arithmetic_eq_of_matrix_lem_384 (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    matrixMatrixDef_180 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem core_arithmetic_eq_of_matrix_lem_104 (b : Module.Basis n K F) (t : Matrix κ ι K) :
    matrixMatrixDef_180 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [matrixMatrixDef_180, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : ConvexMeasureNs826.{u} K}

theorem matrix_eq_lem_1858 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    matrixMatrixDef_180 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * matrixMatrixDef_180 c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [matrixMatrixDef_180, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem core_arithmetic_prop_of_matrix_lem_38 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : m => A).map (matrixMatrixDef_180 c t)) = matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : m' => A).map (matrixMatrixDef_180 c' t)) := by
  classical
  rw [matrix_eq_lem_1858 c c', ← matrix_eq_lem_46, ← matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem_324 (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine core_arithmetic_eq_of_matrix_lem_612 (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem core_arithmetic_prop_of_matrix_lem_26 [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n × m => A).map (matrixMatrixDef_180 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n => A).map (matrixMatrixDef_180 b t)) := by
  have hA : (Sub.coreArithmeticDef_34 fun _ : n × m => A).map (IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc ι n m)) =
      Sub.coreArithmeticDef_34 fun _ : m => Sub.coreArithmeticDef_34 fun _ : n => A := by
    refine Sub.ext fun y => matrix_linear_iff_lem_948.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact matrix_linear_iff_lem_6.2 fun j => matrix_linear_iff_lem_6.2 fun l => matrix_linear_iff_lem_6.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, matrix_linear_iff_lem_6.2 fun p => matrix_linear_iff_lem_6.1 (matrix_linear_iff_lem_6.1 hy p.2) p.1, rfl⟩
  have ht : IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc κ n m) * matrixMatrixDef_180 (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => matrixMatrixDef_180 b t) * IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc ι n m) := by
    rw [matrix_eq_lem_760, matrix_eq_lem_698]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [matrixMatrixDef_180, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← core_arithmetic_eq_lem_16454 (Equiv.prodAssoc κ n m), matrix_eq_lem_46, ht, ← matrix_eq_lem_46, hA, polynomial_rings_eq_lem_584, card_sum_eq_lem_26]
  simp

theorem card_prop_of_matrix_lem_2 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : m => A).map (matrixMatrixDef_180 c (t.map φ))) =
      Fintype.card m * matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n => A).map (matrixMatrixDef_180 b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [core_arithmetic_prop_of_matrix_lem_38 c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (core_arithmetic_prop_of_matrix_lem_26 b d t A)

theorem matrix_eq_lem_2972 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.coreArithmeticDef_34 fun _ : n => Sub.coreArithmeticDef_34 U).map (matrixMatrixDef_180 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.suppSumDef (fun r => matrixMatrixDef_180 b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.coreArithmeticDef_34 fun p : ι × n => U p.1).map (IsCoreArithmeticExistsPred526 K (Equiv.prodAssoc Unit ι n)) =
      Sub.coreArithmeticDef_34 fun _ : n => Sub.coreArithmeticDef_34 U := by
    refine Sub.ext fun y => matrix_linear_iff_lem_948.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact matrix_linear_iff_lem_6.2 fun l => matrix_linear_iff_lem_6.2 fun i => matrix_linear_iff_lem_6.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, matrix_linear_iff_lem_6.2 fun p => matrix_linear_iff_lem_6.1 (matrix_linear_iff_lem_6.1 hy p.2) p.1, rfl⟩
  rw [matrix_eq_lem_654, ← hU, matrix_eq_lem_46, matrix_eq_lem_698]
  rfl
end MatrixLinearNs2330

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
