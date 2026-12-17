module
public import Proofs.Matrix.MatrixTendstoNhdsDefs7

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sum_mem_of_submodule_finset_lem_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def matrixDef_22 (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem finset_le_lem_31 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (aux_sym_10991 R fun _ : Unit => i)).map (matrixDef_22 R i) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.eq_of_finset_lem_355]
  intro x hx
  have hx' : x = ∑ i, aux_sym_47 M.W (matrixDef_22 R i) (aux_sym_47 M.W (aux_sym_10991 R fun _ : Unit => i) x) := by
    funext k
    simp [aux_sym_47, matrixDef_22, aux_eq_lem_8387, Finset.sum_apply, ite_smul, aux_sym_10991]
  rw [hx']
  refine sum_mem_of_submodule_finset_lem_2 _ _ (fun i => ?_) _
  simp only [AuxStruct26.Sub.eq_of_matrix_lem_4]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace AuxNs5775
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} (h_step_21536 : AuxNs5775 T ω f)

theorem eq_of_finset_lem_131 {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → h_step_21536.Q.toAuxStruct26.Sub κ) : h_step_21536.J κ (s.sup A) = s.sup fun i => h_step_21536.J κ (A i) := by
  refine Finset.induction_on s (by simp [h_step_21536.aux_eq_lem_322]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, h_step_21536.aux_eq_lem_515, ih]

def aux_sym_7042 (B : AuxNs3670 T ω f) : h_step_21536.Q.toAuxStruct26.Sub Unit := h_step_21536.auxDef_13705 (B.u Unit)

theorem aux_eq_lem_2674 (B : AuxNs3670 T ω f) : h_step_21536.J Unit (h_step_21536.aux_sym_7042 B) = B.u Unit :=
  h_step_21536.aux_eq_lem_2246 (B.aux_sym_940 Unit)

theorem aux_eq_lem_9649 (B : AuxNs3670 T ω f) (κ : Type) [Fintype κ] :
    h_step_21536.J κ ((h_step_21536.aux_sym_7042 B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc h_step_21536.J κ ((h_step_21536.aux_sym_7042 B).pow κ) ≤ h_step_21536.J κ (Finset.univ.sup fun i : κ =>
          (((h_step_21536.aux_sym_7042 B).pow κ).map (aux_sym_10991 ℤ fun _ : Unit => i)).map (matrixDef_22 ℤ i)) :=
          (h_step_21536.J κ).monotone (finset_le_lem_31 _)
      _ ≤ B.u κ := by
        rw [h_step_21536.eq_of_finset_lem_131]
        refine Finset.sup_le fun i _ => ?_
        rw [h_step_21536.aux_sym_6333]
        have h1 : h_step_21536.J Unit (((h_step_21536.aux_sym_7042 B).pow κ).map (aux_sym_10991 ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← h_step_21536.aux_eq_lem_2674 B]
          refine (h_step_21536.J Unit).monotone ?_
          rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_lem_486]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (AuxStruct26.Sub.aux_lem_91 _ h1 : matrixDef_296 T ω _ _ ≤ matrixDef_296 T ω _ _).trans (B.op _)
  · have hX := h_step_21536.aux_eq_lem_2246 (B.aux_sym_940 κ)
    rw [← hX]
    refine (h_step_21536.J κ).monotone ?_
    rw [AuxStruct26.Sub.aux_lem_486]
    refine Finset.le_inf fun i _ => ?_
    rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, ← (h_step_21536.J Unit).le_iff_le, h_step_21536.aux_sym_6333, hX, h_step_21536.aux_eq_lem_2674]
    exact B.op _

end AuxNs5775

end aux_sym_9833.Field
