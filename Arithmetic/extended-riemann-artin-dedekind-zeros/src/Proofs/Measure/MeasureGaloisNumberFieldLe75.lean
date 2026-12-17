module

public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberFieldLe87
public import Proofs.Measure.MeasureFinsetCardExists

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs90
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_4337 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)), (∀ z, E.AuxNs421 m r (q z)) →
      (∀ z, E.AuxNs421 m r (q' z)) → E.auxDef_4480 X →
      ∃ X' : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q' z), E.auxDef_4480 X' ∧
        ∀ z, aux_sym_297 (fun o => E.aux_sym_81 r (X z) o ≠ E.aux_sym_81 r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := MeasureGaloisNs219.aux_lem_24376 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ h_step_5837 h_step_14429 f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := h_step_5837
  haveI : ∀ z, Nonempty (Θ z) := h_step_14429
  obtain ⟨W, h_step_16836, hout⟩ := MeasureFinsetNs.aux_exists_lem_490 Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (aux_iff_lem_1763.mp h_step_16836).1 z

end aux_sym_10207.AuxNs3964.MeasureGaloisNs90

end
