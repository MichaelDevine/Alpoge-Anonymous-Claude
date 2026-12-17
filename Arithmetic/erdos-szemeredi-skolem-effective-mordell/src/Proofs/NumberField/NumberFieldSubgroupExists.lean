import Proofs.NumberField.NumberFieldPadicPolyLt

namespace AuxNs372

open NumberField AuxNs1944
variable {K : AuxStruct297}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (AuxNs181 K) M} {ρ' : Representation R (AuxNs181 K) M'}
  {e : M →+ M' →+ Additive aux_sym_4014ˣ} {i : Γ →* AuxNs181 K}
variable [NumberField K] [Finite M] {w : AuxNs5604 K} {E : AuxNs79 w}

theorem aux_lem_20938 {N : Subgroup (AuxNs181 K)} (ho : subgroupFinsetDef_9 N) :
    {w : AuxNs5604 K | ∃ g, auxDef_11916 w g ∧ g ∉ N}.Finite :=
  AuxNs4347.aux_lem_20938 ho

end

end AuxNs372
