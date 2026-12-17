module
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty6
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.ZMod.ZmodFinsetCard14
import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field

namespace MeasureGaloisNs225

theorem aux_ne_lem_21 {a b l l' : ℕ} (h : l ≠ l') : aux_sym_225 a l ≠ aux_sym_225 b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [aux_sym_225] at this
  exact h this

def aux_sym_9805 (Y M : ℕ) : aux_sym_1797 → ZMod Y × ZMod M × ZMod M := aux_sym_352 (aux_sym_271 Y 0) (aux_sym_352 (aux_sym_271 M 1) (aux_sym_271 M 2))

theorem aux_lem_20449 (Y M : ℕ) : Loc (aux_sym_9805 Y M) :=
  Loc.aux_sym_352 ⟨_, AuxNs325.finset_lem_55 Y 0⟩ (Loc.aux_sym_352 ⟨_, AuxNs325.finset_lem_55 M 1⟩ ⟨_, AuxNs325.finset_lem_55 M 2⟩)

theorem aux_le_lem_5887 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.aux_sym_1597 Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.card_lem_2; omega⟩
  unfold AuxNs1686.aux_sym_1597
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}

theorem of_alg_hom_lem_93 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    auxDef_10189 (T.U β N') (aux_sym_9805 Y (w.aux_sym_1597 Y N')) := by
  intro o o' h
  have h0 : aux_sym_271 Y 0 o = aux_sym_271 Y 0 o' := congrArg Prod.fst h
  have h1 : aux_sym_271 (w.aux_sym_1597 Y N') 1 o = aux_sym_271 (w.aux_sym_1597 Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [AuxNs1686.AuxNs6106.U, AuxNs1686.AuxNs6106.algHomDef_98, AuxNs1686.algHomDef_175, h0, h1]

theorem of_alg_hom_lem_149 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    auxDef_10189 (T.U' β N') (aux_sym_9805 Y (w.aux_sym_1597 Y N')) := by
  intro o o' h
  have h0 : aux_sym_271 Y 0 o = aux_sym_271 Y 0 o' := congrArg Prod.fst h
  have h2 : aux_sym_271 (w.aux_sym_1597 Y N') 2 o = aux_sym_271 (w.aux_sym_1597 Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [AuxNs1686.AuxNs6106.U', AuxNs1686.AuxNs6106.algHomDef_73, AuxNs1686.algHomDef_175, h0, h2]

theorem of_alg_hom_lem_95 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    auxDef_10189 (T.AuxNs34 β N' l) (aux_sym_9805 Y (w.aux_sym_1597 Y N')) := by
  intro o o' h
  have hU := of_alg_hom_lem_93 T β N' o o' h
  have hU' := of_alg_hom_lem_149 T β N' o o' h
  have h_step_4577 : T.aux_sym_3093 β N' o = T.aux_sym_3093 β N' o' := by
    unfold AuxNs1686.AuxNs6106.aux_sym_3093
    rw [hU, hU']
  simp only [AuxNs1686.AuxNs6106.AuxNs34, AuxNs1686.AuxNs6106.aux_sym_2277, hU, hU', h_step_4577]

end MeasureGaloisNs225

end aux_sym_9833.Field.AuxNs305
