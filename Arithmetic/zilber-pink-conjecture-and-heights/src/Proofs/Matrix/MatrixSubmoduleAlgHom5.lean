module

public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem matrix_lem_104 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => aux_sym_47 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      aux_sym_47 W t fun i => x (i, j) := by
  funext k
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem aux_eq_lem_1473 {M : AuxStruct26.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.aux_decl_151 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.aux_decl_151 fun j => (A j).map t := by
  ext y
  simp only [aux_sym_206, aux_sym_46]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (matrix_lem_104 t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (matrix_lem_104 t _ j) k).trans (congrFun (hxy j) k)⟩

theorem matrix_le_lem_32 {M : AuxStruct26.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.aux_decl_151 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.aux_decl_151 fun _ : J' => A := by
  refine iff_of_matrix_lem_7.2 fun x hx => iff_of_matrix_lem.2 (aux_sym_46.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (aux_sym_46.1 hx j) using 1
  funext k
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem eq_of_matrix_lem_314 {M : AuxStruct26.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.aux_decl_151 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.aux_decl_151 fun _ : J' => A := by
  refine le_antisymm (matrix_le_lem_32 P A) ?_
  have := aux_lem_91 ((1 : Matrix ι ι R) ⊗ₖ P) (matrix_le_lem_32 Q A)
  rwa [aux_eq_lem_195, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.aux_lem_78] at this

omit [Fintype κ] [Fintype J] in
theorem aux_lem_8120 (f : κ → ι) (t : Matrix ι J R) : aux_sym_10991 R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [aux_sym_10991]

omit [Fintype ι] [Fintype J] in
theorem eq_of_matrix_lem_211 (t : Matrix J κ R) (e : κ ≃ ι) : t * aux_sym_10991 R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [aux_sym_10991, Equiv.eq_symm_apply, eq_comm]

theorem eq_of_matrix_lem_642 {M : aux_sym_3844.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : aux_sym_6360 (A.map t : M.Sub κ) = aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A, AuxStruct26.Sub.eq_of_matrix_lem_11 h, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

theorem aux_eq_lem_10618 {M : aux_sym_3844.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    aux_sym_6360 (A.map (aux_sym_10991 R e) : M.Sub κ) = aux_sym_6360 A := by
  classical
  exact eq_of_matrix_lem_642 (s := aux_sym_10991 R e.symm) (by rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem aux_lem_32871 (B : J → J' → M.Sub ι) :
    (Sub.aux_decl_151 fun p : J' × J => B p.2 p.1).map (aux_sym_10991 R (Equiv.prodAssoc ι J' J)) =
      Sub.aux_decl_151 fun j => Sub.aux_decl_151 fun j' => B j j' := by
  ext y
  simp only [aux_iff_lem_1537, aux_sym_46]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section aux_sym_8954
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def matrixDef_203 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem eq_of_matrix_lem_381 (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    matrixDef_203 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [matrixDef_203, Algebra.leftMulMatrix_eq_repr_mul]

theorem matrix_alg_hom_eq_lem (b : Module.Basis n K F) (t : Matrix κ ι K) :
    matrixDef_203 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [eq_of_matrix_lem_381, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : aux_sym_3844.{u} K}

theorem matrix_eq_lem_210 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    matrixDef_203 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * matrixDef_203 c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [matrixDef_203, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem of_matrix_lem_131 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : m => A).map (matrixDef_203 c t)) =
      aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : m' => A).map (matrixDef_203 c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [matrix_eq_lem_210 c c' t, ← aux_eq_lem_195, ← aux_eq_lem_195, eq_of_matrix_lem_314 h₁,
    eq_of_matrix_lem_642 (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem alg_hom_card_of_matrix_lem [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n × m => A).map (matrixDef_203 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n => A).map (matrixDef_203 b t)) := by
  have h_step_47478 : matrixDef_203 (b.smulTower d) (t.map (algebraMap F E)) =
      aux_sym_10991 K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => matrixDef_203 b t) *
        aux_sym_10991 K (Equiv.prodAssoc ι n m) := by
    rw [aux_lem_8120, eq_of_matrix_lem_211]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [eq_of_matrix_lem_381, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [h_step_47478, ← aux_eq_lem_195, ← aux_eq_lem_195, aux_eq_lem_10618,
    aux_lem_32871 (fun (_ : m) (_ : n) => A), aux_eq_lem_1473, sum_eq_lem_443]
  simp

theorem card_of_matrix_alg_hom_lem (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : m => A).map (matrixDef_203 c (t.map φ))) =
      Fintype.card m * aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n => A).map (matrixDef_203 b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, of_matrix_lem_131 c (b.smulTower d),
    alg_hom_card_of_matrix_lem, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem matrix_i_sup_lem_4 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.aux_decl_151 fun _ : n => Sub.aux_decl_151 U).map (matrixDef_203 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.aux_sym_139 (fun r => matrixDef_203 b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have h_step_47478 : matrixDef_203 b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => matrixDef_203 b t r q.2) *
        aux_sym_10991 K (Equiv.prodAssoc Unit ι n).symm := by
    rw [eq_of_matrix_lem_211]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [matrixDef_203]
  rw [h_step_47478, ← aux_lem_32871 (M := M.toAuxStruct26) fun (_ : n) => U, aux_eq_lem_195, Matrix.mul_assoc,
    aux_eq_lem_16193, Equiv.self_comp_symm, aux_eq_lem_6557, Matrix.mul_one]
  exact (aux_sym_3844.matrix_i_sup_lem (matrixDef_203 b t) fun p => U p.1).symm
end aux_sym_8954

end aux_sym_4249.AuxNs6263
