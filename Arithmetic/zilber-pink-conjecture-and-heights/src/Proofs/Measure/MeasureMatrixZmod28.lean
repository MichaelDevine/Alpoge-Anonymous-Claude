module
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Measure.MeasureMatrixZmodLe10
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4250
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem AuxNs6901.aux_sym_4795 {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L')
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) : AuxNs2909 (aux_sym_352 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact AuxNs2796.aux_lem_12961 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end aux_sym_9833.Cone.AuxNs4250
