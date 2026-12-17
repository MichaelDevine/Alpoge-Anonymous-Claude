module

public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

def AuxNs6591 (A : aux_sym_279) (u : A.M.F) : Prop := ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs392 ∧ A.F x = u

def distDef_18 (A : aux_sym_279) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : aux_sym_1917 aux_sym_247), x.AuxNs392 → x'.AuxNs392 →
    dist ((A.pl ℓ).aux_sym_344 (A.F x)) ((A.pl ℓ).aux_sym_344 (A.F x')) = dist (A.F x).aux_sym_2728 (A.F x').aux_sym_2728

end aux_sym_9833
