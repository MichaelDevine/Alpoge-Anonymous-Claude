import Proofs.NumberField.NumberFieldFinrankLog20

namespace aux_sym_5167.Flat

def SlopeTwoExplicitInternal : Prop := SlopeTwoWithInternal (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def SlopeOneExplicit2 : Prop :=
  SlopeOneWithInternal (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end aux_sym_5167.Flat
