module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open aux_sym_5167.V aux_sym_5167.V.AuxNs1934

theorem aux_lem_5299 : subfieldDef_12 := by
  intro X g hX
  let F : IntermediateField ℚ X.K :=
    (Subfield.closure (X.z.A : Set X.K)).toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    apply Subfield.subset_closure
    rcases i with k | l
    · exact X.mem.1 k
    · exact X.mem.2.1 l
  have htop : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) = ⊤ := aux_sym_5167.V.aux_sym_7037.Field.AuxNs302.top hX
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField ℚ X.K))

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
