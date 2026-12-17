module

public import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem matrix_lem_104 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => aux_sym_47 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = aux_sym_47 W t fun i => x (i, j) := by
  funext k
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem aux_eq_lem_1473 {M : AuxStruct26.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.aux_decl_151 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.aux_decl_151 fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact aux_sym_46.2 fun j => ⟨_, aux_sym_46.1 hx j, (matrix_lem_104 t x j).symm⟩
  · choose x hx e using fun j => aux_sym_206.1 (aux_sym_46.1 hy j)
    exact ⟨fun p => x p.2 p.1, aux_sym_46.2 hx, funext fun p =>
      (congrFun (matrix_lem_104 t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem matrix_le_lem_32 {M : AuxStruct26.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.aux_decl_151 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.aux_decl_151 fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine aux_sym_46.2 fun j' => ?_
  have e : (fun i => aux_sym_47 M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (aux_sym_46.1 hx j)

theorem eq_of_matrix_lem_314 {M : AuxStruct26.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.aux_decl_151 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.aux_decl_151 fun _ : J' => A := by
  refine le_antisymm (matrix_le_lem_32 P A) ?_
  rw [← Sub.aux_lem_78 (Sub.aux_decl_151 fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← aux_eq_lem_195]
  exact aux_lem_91 _ (matrix_le_lem_32 Q A)

omit [Fintype κ] [Fintype J] in
theorem aux_lem_8120 (f : κ → ι) (t : Matrix ι J R) : aux_sym_10991 R f * t = t.submatrix f id := eq_of_matrix_lem_103 f t

omit [Fintype ι] [Fintype J] in
theorem eq_of_matrix_lem_211 (t : Matrix J κ R) (e : κ ≃ ι) : t * aux_sym_10991 R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [aux_sym_10991]
  · simp [aux_sym_10991, ← e.symm_apply_eq, h.symm]

theorem eq_of_matrix_lem_642 {M : aux_sym_3844.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : aux_sym_6360 (A.map t : M.Sub κ) = aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A, eq_of_matrix_lem_11 h, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

theorem aux_eq_lem_10618 {M : aux_sym_3844.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : aux_sym_6360 (A.map (aux_sym_10991 R e) : M.Sub κ) = aux_sym_6360 A := by
  classical
  refine eq_of_matrix_lem_642 (s := aux_sym_10991 R e.symm) ?_ A
  rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]
end Blocks

section aux_sym_8954
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def matrixDef_203 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem eq_of_matrix_lem_381 (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    matrixDef_203 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem matrix_alg_hom_eq_lem (b : Module.Basis n K F) (t : Matrix κ ι K) :
    matrixDef_203 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [matrixDef_203, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : aux_sym_3844.{u} K}

theorem matrix_eq_lem_210 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    matrixDef_203 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * matrixDef_203 c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [matrixDef_203, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem of_matrix_lem_131 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : m => A).map (matrixDef_203 c t)) = aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : m' => A).map (matrixDef_203 c' t)) := by
  classical
  rw [matrix_eq_lem_210 c c', ← aux_eq_lem_195, ← aux_eq_lem_195, eq_of_matrix_lem_314 (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine eq_of_matrix_lem_642 (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem alg_hom_card_of_matrix_lem [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n × m => A).map (matrixDef_203 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n => A).map (matrixDef_203 b t)) := by
  have hA : (Sub.aux_decl_151 fun _ : n × m => A).map (aux_sym_10991 K (Equiv.prodAssoc ι n m)) =
      Sub.aux_decl_151 fun _ : m => Sub.aux_decl_151 fun _ : n => A := by
    refine Sub.ext fun y => aux_iff_lem_1537.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact aux_sym_46.2 fun j => aux_sym_46.2 fun l => aux_sym_46.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, aux_sym_46.2 fun p => aux_sym_46.1 (aux_sym_46.1 hy p.2) p.1, rfl⟩
  have ht : aux_sym_10991 K (Equiv.prodAssoc κ n m) * matrixDef_203 (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => matrixDef_203 b t) * aux_sym_10991 K (Equiv.prodAssoc ι n m) := by
    rw [aux_lem_8120, eq_of_matrix_lem_211]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [matrixDef_203, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← aux_eq_lem_10618 (Equiv.prodAssoc κ n m), aux_eq_lem_195, ht, ← aux_eq_lem_195, hA, aux_eq_lem_1473, sum_eq_lem_443]
  simp

theorem card_of_matrix_alg_hom_lem (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : m => A).map (matrixDef_203 c (t.map φ))) =
      Fintype.card m * aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n => A).map (matrixDef_203 b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [of_matrix_lem_131 c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (alg_hom_card_of_matrix_lem b d t A)

theorem matrix_i_sup_lem_4 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.aux_decl_151 fun _ : n => Sub.aux_decl_151 U).map (matrixDef_203 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.aux_sym_139 (fun r => matrixDef_203 b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.aux_decl_151 fun p : ι × n => U p.1).map (aux_sym_10991 K (Equiv.prodAssoc Unit ι n)) =
      Sub.aux_decl_151 fun _ : n => Sub.aux_decl_151 U := by
    refine Sub.ext fun y => aux_iff_lem_1537.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact aux_sym_46.2 fun l => aux_sym_46.2 fun i => aux_sym_46.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, aux_sym_46.2 fun p => aux_sym_46.1 (aux_sym_46.1 hy p.2) p.1, rfl⟩
  rw [matrix_i_sup_lem, ← hU, aux_eq_lem_195, eq_of_matrix_lem_211]
  rfl
end aux_sym_8954

end aux_sym_4249.AuxNs6263
