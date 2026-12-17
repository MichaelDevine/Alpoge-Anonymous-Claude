module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def aux_sym_6503.expDef_36 (g : aux_sym_6503) (L : ℕ) : ℝ := Real.exp (L * g.η)

def aux_sym_6503.auxDef_4211 (g : aux_sym_6503) (L : ℕ) : ℝ := g.β * g.expDef_36 L

end aux_sym_9833
