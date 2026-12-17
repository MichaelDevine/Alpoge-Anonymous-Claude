module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

def zmodDef_211 {q : ℕ} (Ω v : ℕ) (X : aux_sym_1797 → ZMod q) : aux_sym_1797 → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end aux_sym_9833
