module

public import Proofs.General.AuxModule21

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

theorem matrix_lem_104 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => aux_sym_47 W (Matrix.blockDiagonal t) x (k, j)) = aux_sym_47 W (t j) fun i => x (i, j) := by
  funext k; simp [aux_sym_9294, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem matrix_eq_lem_25 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (aux_decl_151 A).map (Matrix.blockDiagonal t) = aux_decl_151 fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := aux_sym_206.1 hx
    exact aux_sym_46.2 fun j => aux_sym_206.2 ⟨_, aux_sym_46.1 hy j, (matrix_lem_104 t y j).symm⟩
  choose y hy e using aux_sym_46.1 h
  exact aux_sym_206.2 ⟨fun p => y p.2 p.1, aux_sym_46.2 hy,
    funext fun p => (congrFun (matrix_lem_104 t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem matrix_eq_lem_333 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (aux_decl_151 B).aux_sym_254 (Matrix.blockDiagonal t) = aux_decl_151 fun j => (B j).aux_sym_254 (t j) :=
  Sub.ext fun x => by simp only [iff_of_matrix_lem, aux_sym_46, matrix_lem_104]

omit [Fintype κ] in
theorem aux_sym_9938 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => aux_sym_47 M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (aux_sym_206.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [aux_sym_9294, Finset.sum_apply]

end AuxStruct26.Sub

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open AuxStruct26 AuxStruct26.Sub

theorem sum_le_lem_446 (U : M.toAuxStruct26.Sub Unit) (V : J → M.toAuxStruct26.Sub Unit) {X : M.toAuxStruct26.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).aux_sym_254 (aux_sym_10991 R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (aux_sym_10991 R fun _ => a) := Sub.aux_iff_lem_16.2 fun u hu => aux_sym_206.2
        ⟨Pi.single a (u ()), by
          simp only [Y, aux_eq_lem_33, eq_of_finset_lem_127, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨aux_lem_614.2 fun i => ?_, fun j hj => aux_iff_lem_777.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.fld_2898 (Y s), add_comm]
      exact add_le_add ih ((M.aux_le_lem_5168 hU _).trans_eq (M.eq_of_matrix_lem_12 _ _ _))
  exact (key _).trans <| (M.aux_le_lem_9646 _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.aux_iff_lem_16.2 fun x hx => aux_iff_lem_777.2 (h x hx j)).trans_eq
    (M.fld_2898 _ _)

end AuxStruct318

end aux_sym_4249
