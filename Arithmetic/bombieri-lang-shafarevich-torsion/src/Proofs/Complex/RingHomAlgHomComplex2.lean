import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem9

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646

theorem AuxNs2843 : AuxStruct3 → ringHomAlgHomComplexDef_12 := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := aux_sym_9017.AuxNs6253.aux_sym_8502 hb.basis ℂ
  have aux_sym_5436 := aux_sym_9017.AuxNs6253.aux_lem_26172 j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.aux_sym_7306 ℂ L).2.1 p _ aux_sym_5436
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨IntermediateFieldMvpolyNs70.aux_lem_433 j hb.fg top, aux_sym_5436.isTranscendenceBasis_iff_isAlgebraic.2 (aux_sym_9017.AuxNs6253.aux_sym_299 j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => IntermediateFieldMvpolyNs70.aux_lem_415 j hb.fg hb.basis aux_sym_5436 top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.aux_sym_7306 k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := IntermediateFieldMvpolyNs70.aux_sym_3533 j (aux_sym_9017.AuxNs6253.aux_injective_lem_163 (F := ℂ) IntermediateFieldMvpolyNs70.aux_sym_8786 j hb.basis aux_sym_5436) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end aux_sym_7646
