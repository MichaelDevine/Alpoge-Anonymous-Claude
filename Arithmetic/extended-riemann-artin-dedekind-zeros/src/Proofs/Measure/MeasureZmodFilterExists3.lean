module
public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_sym_2695 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁))
    (h : AuxNs2909 (fun o => (X₀ o, D o))) :
    ∃ B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q, AuxNs2909 (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := aux_lem_9289 (aux_sym_2880 (κ := κ) Q) h.1
  have hP : AuxNs2909 (aux_sym_352 (fun o => (X₀ o, D o)) E) := aux_sym_3104.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, aux_lem_17925 hP (Equiv.prodAssoc _ _ _)⟩

end aux_sym_10207.Filter.MeasureZmodNs131
