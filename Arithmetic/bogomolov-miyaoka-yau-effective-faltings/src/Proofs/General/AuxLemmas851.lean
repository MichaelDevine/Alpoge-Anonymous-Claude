import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K}

def AuxNs4000.auxDef_187 (Δ : AuxNs4000 X) : AuxNs5216.AuxNs4000 X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.aux_sym_1705, Δ.homogeneous, Δ.proper⟩

theorem AuxNs4000.aux_iff_lem_2083 (Δ : AuxNs4000 X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.algHomDef_213 m τ f ↔ Δ.auxDef_187.algHomDef_213 m τ f := Iff.rfl

end aux_sym_5167.AuxNs4562
