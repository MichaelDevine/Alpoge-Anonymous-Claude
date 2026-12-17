module

public import Proofs.General.CardEq
public import Proofs.Measure.MeasureGaloisNumberFieldIff3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs86
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_20899 (S : AuxNs6424) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : aux_sym_1797 → aux_sym_8728 D q) (hX : AuxNs2909 X) :
    ∃ Lt : AuxNs4832 S D, aux_sym_297 (fun o => ∃ j, (Lt.aux_sym_1535 o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, h_step_16836, hf, hpr⟩ := aux_sym_10207.AuxNs205.card_le_lem_306 hq X hX
  obtain ⟨aux_sym_9184, h_step_50981, h_step_53596⟩ := aux_lem_9289
    (aux_sym_8728 D S.aux_sym_2654 × ((j : Fin S.r) → aux_sym_8728 D (S.N (j + 1))) × (Fin S.r → aux_sym_8728 D S.aux_sym_3030)) (Loc.aux_sym_352 h_step_16836.1 h_step_16836.2.1)
  have hI : Indep (fun o => f (X o) (W o)) aux_sym_9184 :=
    h_step_53596.symm.mono (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h
      rw [h.1, h.2]) (aux_sym_1069.aux_lem_22342 aux_sym_9184)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (aux_sym_9184 o).1, fun o => (aux_sym_9184 o).2.1, fun o => (aux_sym_9184 o).2.2,
    aux_sym_3104.mpr ⟨hf, h_step_50981, hI⟩⟩, hpr⟩

end aux_sym_10207.AuxNs3964.MeasureGaloisNs86

end
