module
public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_sym_2695 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q aux_sym_4692 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero aux_sym_4692]
    (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)
    (hU : AuxNs2909 fun o => (B' o, Z o)) :
    ∃ A : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂, AuxNs2909 fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) hU.1
  exact ⟨E, aux_sym_3104.2 ⟨hE, hU, hI⟩⟩

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682
