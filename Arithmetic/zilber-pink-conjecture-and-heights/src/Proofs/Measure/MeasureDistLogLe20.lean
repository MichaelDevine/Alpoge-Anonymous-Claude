module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureDistLogLe24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A}

theorem dist_log_le_lem_26 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      ω.AuxNs6603 δ fun P => dist (A.auxDef_6224 P w) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ≤ δ ∧
        dist y z ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P z) + δ := by
  obtain ⟨w, h1, h2, -, h3⟩ := dist_log_le_lem_27 hA ω hS hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨w, h1, h2, h3⟩

end aux_sym_9833
