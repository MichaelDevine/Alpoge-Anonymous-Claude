import Proofs.Complex.ComplexMod4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19

set_option autoImplicit false
namespace aux_sym_4729.G
open aux_sym_6671 aux_sym_4729.U.AuxStruct4

theorem aux_sym_8472 : auxDef_5913 := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := aux_eq_lem_2490 L m
  obtain ⟨θ, p, q⟩ : ∃ θ, mvpolySubgroupComplexDef_9 L (aux_sym_94 L J) (aux_sym_3558 L J) (aux_sym_5807 L J) θ M R ζ ∧
      complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) θ = complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') θ' := by
    rw [← h, ← aux_eq_lem_1704 L m, ← aux_eq_lem_1778 h]
    exact ⟨θ', (iff_of_complex_lem_59 L).1 a, rfl⟩
  refine ⟨θ, (iff_of_complex_lem_59 L).2 p, ?_⟩
  unfold auxDef_10500 Over aux_sym_6948 at b ⊢
  rwa [show aux_decl_194 L J θ = aux_decl_194 L J' θ' from q, ← h, ← aux_eq_lem_1778 h, ← aux_eq_lem_14143 h]

end aux_sym_4729.G
