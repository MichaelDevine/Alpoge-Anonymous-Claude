module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField46
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Measure.MeasureGaloisNumberFieldLe206
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_10346 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (f : AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs423 m r f →
      E.AuxNs2658 m r (E.Z ^ k)⁻¹ (E.aux_sym_205 f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := aux_le_lem_16 (L := L) k
  obtain ⟨c₂, hT⟩ := AuxNs1137.aux_le_lem_9117 hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 h_step_38147 hmn hr hch => ?_⟩
  exact hA E (AuxNs3964.AuxNs149.mono (le_max_left _ _) hE) m r (E.aux_sym_205 f) h1 h_step_38147 hmn (AuxNs1137.aux_lem_30752 E hch) hr
    (hT E (AuxNs3964.AuxNs149.mono (le_max_right _ _) hE) m r f h1 h_step_38147 hmn hr hch)

end aux_sym_10207.AuxNs3964

end
