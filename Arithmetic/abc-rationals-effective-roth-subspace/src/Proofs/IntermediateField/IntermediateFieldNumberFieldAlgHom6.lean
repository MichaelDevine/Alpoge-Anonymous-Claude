import Proofs.Galois.GaloisNumberFieldMvpoly12

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open IntermediateField

theorem aux_lem_15728 : galoisNumberFieldFinrankDef_14 := by
  intro F _ _ d hd
  have : Nonempty (F →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  let K := normalClosure ℚ F (AlgebraicClosure ℚ)
  have : NumberField K := ⟨⟩
  have hc : Fintype.card (F →ₐ[ℚ] K) = d :=
    hd ▸ AlgHom.card_of_splits ℚ F K IsNormalClosure.splits
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨(Fintype.equivFinOfCardEq hc).symm⟩⟩

end aux_sym_4781.aux_sym_9190.AuxNs276
