module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
abbrev tensor_liouville_le_lem_2 [IsGalois K L] : Gal(M/K) →* Gal(L/K) :=
  AlgEquiv.restrictNormalHom L

theorem artin_galois_eq_of_galois_lem_16 [IsGalois K L] (g : Gal(M/K)) (y : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (tensor_liouville_le_lem_2 L g • y) = g • algebraMap (𝓞 L) (𝓞 M) y := by
  apply RingOfIntegers.ext
  change algebraMap L M ((tensor_liouville_le_lem_2 L g) (y : L)) = g (algebraMap L M (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

variable (L) in
def primeSpectrumGaloisIdealDef [IsGalois K L] (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 L) × Gal(L/K) :=
  (x.1.comap (algebraMap (𝓞 L) (𝓞 M)), tensor_liouville_le_lem_2 L x.2)

variable (M) in
def idealPrimeSpectrumGaloisDef [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : Set (Ideal (𝓞 M) × Gal(M/K)) :=
  {x | x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := M) v j ∧ primeSpectrumGaloisIdealDef L x = y}

theorem artin_galois_prop_of_prime_spectrum_galois_lem_18 [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 M) × Gal(M/K)} (hx : x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := M) v j) :
    primeSpectrumGaloisIdealDef L x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, fun y => ?_⟩
  · rw [primeSpectrumGaloisIdealDef, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, h2]
  · rw [primeSpectrumGaloisIdealDef, Ideal.mem_comap, map_sub, map_pow, artin_galois_eq_of_galois_lem_16]
    exact h3 _

end

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600
