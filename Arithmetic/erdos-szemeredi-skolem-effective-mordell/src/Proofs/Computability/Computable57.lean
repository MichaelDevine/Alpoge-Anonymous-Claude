module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe16
public import Proofs.NumberField.NumberFieldLogLe4
public import Proofs.General.AuxLemmas925

@[expose] public section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_20251 {G : ℕ → ℕ} (h : numberFieldPlaceMvpolyDef_21 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    numberFieldFinrankFinsetDef_22 g d (aux_sym_1727^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact aux_lem_33305 (h.1.aux_sym_9103 9) (aux_lem_32605 h aux_lem_11162) hg d

theorem computable_le_lem_6 {G : ℕ → ℕ} (hG : Computable G) (h : numberFieldPlaceMvpolyDef_21 G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → numberFieldFinrankFinsetDef_22 g d (A g d) :=
  ⟨fun g d => aux_sym_1727^[15] G (g + d), (computable_lem_286 hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => aux_lem_20251 h hg d⟩

end aux_sym_5167.aux_sym_3096
