module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs1499

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
abbrev aux_sym_81 [IsGalois K L] : Gal(M/K) →* Gal(L/K) :=
  AlgEquiv.restrictNormalHom L

theorem alg_hom_eq_of_galois_lem [IsGalois K L] (g : Gal(M/K)) (y : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (aux_sym_81 L g • y) = g • algebraMap (𝓞 L) (𝓞 M) y := by
  apply RingOfIntegers.ext
  change algebraMap L M ((aux_sym_81 L g) (y : L)) = g (algebraMap L M (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

variable (L) in
def galoisIdealAlgHomDef [IsGalois K L] (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 L) × Gal(L/K) :=
  (x.1.comap (algebraMap (𝓞 L) (𝓞 M)), aux_sym_81 L x.2)

variable (M) in
def galoisIdealDef [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : Set (Ideal (𝓞 M) × Gal(M/K)) :=
  {x | x ∈ idealAlgHomCardDef_3 (L := M) v j ∧ galoisIdealAlgHomDef L x = y}

theorem mem_of_galois_ideal_lem_2 [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 M) × Gal(M/K)} (hx : x ∈ idealAlgHomCardDef_3 (L := M) v j) :
    galoisIdealAlgHomDef L x ∈ idealAlgHomCardDef_3 (L := L) v j := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, fun y => ?_⟩
  · rw [galoisIdealAlgHomDef, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, h2]
  · rw [galoisIdealAlgHomDef, Ideal.mem_comap, map_sub, map_pow, alg_hom_eq_of_galois_lem]
    exact h3 _

end

end aux_sym_10207.AuxNs135.AuxNs1499
