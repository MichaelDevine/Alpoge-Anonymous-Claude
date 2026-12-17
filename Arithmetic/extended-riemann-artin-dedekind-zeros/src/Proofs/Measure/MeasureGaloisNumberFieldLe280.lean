module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.ZMod.ZmodFinsetCardLe6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs144
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem card_le_lem_51 {q : ℕ} [NeZero q] (X : aux_sym_1797 → aux_sym_8728 w.D q) {Δ : Type} [Fintype Δ] (Z : aux_sym_1797 → Δ)
    (hXZ : AuxNs2909 (aux_sym_352 X Z)) (aux_sym_6518 : Δ → 𝓞 L) {aux_sym_8252 : ℕ} (hB : ∀ δ, finsetDef_86 (w.aux_decl_33 1) (aux_sym_6518 δ) ≤ aux_sym_8252) :
    AuxNs2909 (aux_sym_352 (w.auxDef_6287 1 X (aux_sym_6518 ∘ Z)) Z) ∧
      aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 X (aux_sym_6518 ∘ Z)) o ≠ w.algHomDef_175 1 X o + aux_sym_6518 (Z o)) ≤ Fintype.card w.D * aux_sym_8252 / q := by
  obtain ⟨hX, aux_sym_5944, h_step_36911⟩ := aux_sym_3104.mp hXZ
  have hs := Indep.aux_sym_4519 hX h_step_36911 fun δ => Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) q (aux_sym_6518 δ))
  refine ⟨aux_sym_3104.mpr ⟨hs.1, aux_sym_5944, hs.2⟩, ?_⟩
  exact card_le_lem_85 (w.aux_decl_33 1) hX (t := fun o => aux_sym_6518 (Z o))
    (h_step_36911.mono (aux_sym_1069.aux_lem_22342 X) fun _ _ h => congrArg aux_sym_6518 h) fun o => hB (Z o)

end aux_sym_10207.AuxNs205.MeasureGaloisNs144

end
