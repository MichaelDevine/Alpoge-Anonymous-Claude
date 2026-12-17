import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe7

set_option autoImplicit false

open MvPolynomial

namespace aux_sym_7646

theorem aux_lem_19977 : intermediateFieldNumberFieldMvpolyDef_5 := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := aux_sym_4033.aux_sym_8796.AuxNs334 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := aux_sym_7098 F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end aux_sym_7646
