import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.MatrixSubmoduleNs3
open Matrix aux_sym_6671.L

theorem aux_eq_zero_lem_1919 {D : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} (h : D.aux_sym_5787 U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (aux_eq_zero_lem_1310 h _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)

theorem aux_sym_1814 : auxDef_3158 := by
  intro _ aux_sym_4629 aux_sym_5630 S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 (S.C D)) σ y y u m).1
  have M := aux_lem_32166 a.1.1
  have l : D.aux_decl_364 y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.aux_decl_364 y ⊔ U ⊓ D.aux_sym_5619 (D.aux_decl_364 y) := le_antisymm (fun z h => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_zero_of_submodule_lem_9 _ (aux_eq_zero_lem_1919 (aux_lem_4423 M)) z
    have c := sub_mem h (l aux_sym_8407)
    exact Submodule.mem_sup.2 ⟨b, aux_sym_8407, z - b, ⟨c, aux_iff_lem_1823.2 fun x k => aux_eq_zero_lem_1919 (aux_lem_4423 M) _ (a.2 x (l k) _ c) fun t r => by
      rw [aux_eq_lem_8861, aux_sym_6691 _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((aux_sym_2902.k D u u' w U U ((congrArg₂ (AuxNs339 u) e e).mpr ((aux_sym_2902.k D u u' w _ _
    (aux_sym_4629 S D σ y y u m).2.1).2.1 (U ⊓ D.aux_sym_5619 (D.aux_decl_364 y)) (U ⊓ D.aux_sym_5619 (D.aux_decl_364 y)) fun N q a h => ⟨a, h, fun i => aux_sym_5630 D _ σ y u m a
      (aux_iff_lem_1689.1 (aux_sym_7515 h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => aux_sym_2902.aux_injective_lem_79 (sub_eq_zero.1 (aux_eq_zero_lem_1919 (aux_lem_4423 a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • aux_sym_7755 z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end aux_sym_6671.H.MatrixSubmoduleNs3
