module
public import Proofs.Measure.MeasurableMeasureZmod16

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

def zmodDef_211 {q : ℕ} (Ω v : ℕ) (X : aux_sym_1797 → ZMod q) : aux_sym_1797 → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end aux_sym_9833
