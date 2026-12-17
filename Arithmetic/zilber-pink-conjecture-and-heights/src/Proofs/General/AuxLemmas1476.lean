module

public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249

def auxDef_10404 (A : aux_sym_279) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.aux_sym_332 ((A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S) ⊓ (A.pl P).T.aux_sym_3054 1 (A.aux_sym_2528 P S')) =
      aux_sym_3844.aux_sym_6360 (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end aux_sym_9833
