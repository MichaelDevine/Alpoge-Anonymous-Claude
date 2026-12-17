module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureExists

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_31689 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (hX : E.auxDef_4480 X) :
    ∃ (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.aux_exists_lem_9
    (Θ := (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end aux_sym_10207.AuxNs3964.AuxNs2437

end
