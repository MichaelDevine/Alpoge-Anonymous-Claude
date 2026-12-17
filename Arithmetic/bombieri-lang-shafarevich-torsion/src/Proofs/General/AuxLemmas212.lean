module
public import Proofs.MvPolynomial.MvpolyPrimeComputableDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def auxDef_10721 : Prop :=
  ∀ T C : ℕ → ℕ, mvpolyAevalSumDef_7 T C →
    primeCoeffSumDef_4 (auxDef_8019 T) (auxDef_5424 T C)
      (fun _ _ => 0)

end aux_sym_5167.aux_sym_6953
