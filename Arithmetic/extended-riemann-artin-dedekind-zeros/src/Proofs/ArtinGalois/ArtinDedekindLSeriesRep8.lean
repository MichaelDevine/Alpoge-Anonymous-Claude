module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal

@[expose] public section

namespace ArtinDedekindLSeries

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def repDef_8 (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  combinatorics_graph_prop_lem_596 (artinGaloisDef_436 K M) (galoisDef_2 fun g : Gal(M/K) => zetaLseriesDef_10 ρ (AlgEquiv.restrictNormalHom L g))

end

end ArtinDedekindLSeries
