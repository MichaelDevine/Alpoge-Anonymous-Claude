module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def algHomComplexDef_18 (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  subgroup_complex_aux (algHomSubgroupDef_2 K M) (complexDef_201 fun g : Gal(M/K) => complexDef_448 ρ (AlgEquiv.restrictNormalHom L g))

end

end aux_sym_10207
