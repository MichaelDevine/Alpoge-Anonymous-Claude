import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly155
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2521
open Matrix aux_sym_6671.L

theorem aux_decl_445 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (aux_sym_5630 : auxDef_10135) (S : aux_sym_10109) : auxDef_11578 S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 (S.C D)) σ y y u m).1
  have o := aux_lem_4423 a
  obtain ⟨V, l, t, e⟩ := (aux_sym_5655 D U y).1 o
  have q : aux_sym_4713 V ⊓ D.pp y = aux_sym_4713 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 l)) (by
    rw [finrank_eq_lem_40 o, finrank_eq_lem_40 t.1]; exact Nat.mul_le_mul_left 2 ((aux_sym_5791 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : aux_sym_5898 D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ aux_sym_8218 z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_zero_of_submodule_lem_9 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (aux_eq_zero_lem_1310 t.1 _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)) z
    have c := sub_mem k (l aux_sym_8407)
    exact Submodule.mem_sup.2 ⟨b, aux_sym_8407, z - b, ⟨c, (h _).2 (aux_eq_zero_lem_1310 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [aux_eq_lem_8861, aux_eq_zero_lem_1400 aux_sym_6691 _ (aux_sym_10238 t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (AuxNs339 u) s s).mpr ((aux_sym_2902.k D u u' w _ _ (aux_sym_8463 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => aux_sym_5630 D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end aux_sym_6671.AuxNs2521
