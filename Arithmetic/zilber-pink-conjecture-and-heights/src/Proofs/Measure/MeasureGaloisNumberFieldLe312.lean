module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq156

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_log_le_lem_26 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.aux_sym_9065 * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.AuxNs6603 δ fun P => dist (w.aux_sym_27 P v) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) ≤ δ ∧
        dist y z ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := dist_log_le_lem_27 w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end aux_sym_9833.Field.AuxNs305
