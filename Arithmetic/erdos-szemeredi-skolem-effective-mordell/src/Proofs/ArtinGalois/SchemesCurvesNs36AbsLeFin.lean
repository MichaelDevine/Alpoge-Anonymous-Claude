import Proofs.CoreArithmetic.CoreArithmeticNs2540NormAbsExists

namespace SchemesCurvesNs36

open NumberField ArtinGaloisNs790
variable {K : AlgClosureLoc10}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (CoreArithmeticNs92 K) M} {ρ' : Representation R (CoreArithmeticNs92 K) M'}
  {e : M →+ M' →+ Additive AlgebraicNumbersˣ} {i : Γ →* CoreArithmeticNs92 K}
variable [NumberField K] [Finite M] {w : ArtinGaloisNs2550 K} {E : CoreArithmeticNs40 w}

theorem abs_le_of_fin_place_lem_2 {N : Subgroup (CoreArithmeticNs92 K)} (ho : IsArtinGaloisExistsPred498 N) :
    {w : ArtinGaloisNs2550 K | ∃ g, IsCoreArithmeticLePred428 w g ∧ g ∉ N}.Finite :=
  CoreArithmeticNs2540.abs_le_of_fin_place_lem_2 ho

end

end SchemesCurvesNs36
