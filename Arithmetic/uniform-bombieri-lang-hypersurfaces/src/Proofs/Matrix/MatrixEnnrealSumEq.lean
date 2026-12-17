module

public import Proofs.General.AuxModule21

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

theorem matrix_lem_104 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => aux_sym_47 W (Matrix.blockDiagonal t) x (k, j)) = aux_sym_47 W (t j) fun i => x (i, j) := by
  funext k
  simp [aux_sym_9294, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem matrix_eq_lem_25 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (aux_decl_151 A).map (Matrix.blockDiagonal t) = aux_decl_151 fun j => (A j).map (t j) := by
  refine aux_eq_lem_16641 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact aux_sym_46.2 fun j => ⟨_, aux_sym_46.1 hx j, (matrix_lem_104 t x j).symm⟩
  · choose x hx e using aux_sym_46.1 hy
    refine ⟨fun p => x p.2 p.1, aux_sym_46.2 hx, funext fun p => ?_⟩
    exact (congrFun (matrix_lem_104 t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem matrix_eq_lem_333 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (aux_decl_151 B).aux_sym_254 (Matrix.blockDiagonal t) = aux_decl_151 fun j => (B j).aux_sym_254 (t j) :=
  aux_eq_lem_16641 fun x => by simp only [iff_of_matrix_lem, aux_sym_46, matrix_lem_104]

omit [Fintype κ] in
theorem aux_sym_9938 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => aux_sym_47 M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => aux_sym_47 M.W t x k) = ∑ i, aux_sym_47 M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [aux_sym_9294]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end AuxStruct26.Sub

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open AuxStruct26 AuxStruct26.Sub

theorem sum_le_lem_446 (U : M.toAuxStruct26.Sub Unit) (V : J → M.toAuxStruct26.Sub Unit) {X : M.toAuxStruct26.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.sum_eq_lem_805 fun _ => U]
  refine le_trans ?_ (M.aux_le_lem_1306 (matrixDef_26 R (Prod.snd : Unit × J → J)) _ _)
  refine (M.aux_le_lem_5168 (fun y hy => ?_) _).trans (M.aux_le_lem_9646 _ ?_)
  · exact ⟨fun j => y ((), j), aux_lem_614.2 (aux_sym_46.1 hy), aux_eq_lem_2384 _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [aux_eq_lem_2384]
    exact aux_sym_46.2 (h x hx)
end AuxStruct318

end aux_sym_4249
