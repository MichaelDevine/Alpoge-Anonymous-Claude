module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureSubgroupFinsetEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem eq_of_zmod_lem_306 {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : aux_sym_1797 → ZMod q₀} {Y : aux_sym_1797 → ZMod q'}
    (h : AuxNs2909 (aux_sym_352 X Y)) (v : ℤ) :
    ∃ g : auxDef_4947, aux_decl_574 g X = aux_sym_76 X (fun o => -v * aux_sym_1850 Y o) ∧ aux_decl_574 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := aux_sym_3104.1 h
  obtain ⟨g, hg, h_step_5591⟩ := aux_lem_23983 hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, h_step_5591⟩
  rw [hg]
  funext o
  simp [aux_sym_76, aux_sym_1850]

end aux_sym_9833
