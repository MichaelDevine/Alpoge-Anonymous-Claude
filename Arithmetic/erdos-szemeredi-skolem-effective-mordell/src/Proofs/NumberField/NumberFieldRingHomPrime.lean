import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944

def numberFieldRingHomPrimeDef_5 : Prop :=
  ∀ (k : AuxStruct297) [NumberField k] (p : ℕ) [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) (z : aux_sym_4014),
    (∀ g : AuxNs181 k, ringHomPrimeNormDef_7 e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end AuxNs1944
