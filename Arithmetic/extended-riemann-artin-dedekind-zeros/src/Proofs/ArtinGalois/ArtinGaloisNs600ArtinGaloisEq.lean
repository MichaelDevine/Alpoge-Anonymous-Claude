module

public import Proofs.ArtinGalois.ArtinGaloisNs600TensorLiouvilleLe

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

namespace ArtinGaloisNs4

theorem artin_galois_eq_lem_1238 (g : Gal(M/K)) (a : 𝓞 K) :
    g • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
  apply RingOfIntegers.ext
  change g (algebraMap K M (a : K)) = algebraMap K M (a : K)
  exact g.commutes _

def idealIdealDef_32 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) :=
  (τ • x.1, τ * x.2 * τ⁻¹)

theorem artin_galois_eq_of_ideal_lem_80 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    idealIdealDef_32 τ⁻¹ (idealIdealDef_32 τ x) = x := by
  refine Prod.ext (inv_smul_smul τ x.1) ?_
  change τ⁻¹ * (τ * x.2 * τ⁻¹) * τ⁻¹⁻¹ = x.2
  group

theorem artin_galois_eq_of_ideal_lem_48 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    idealIdealDef_32 τ (idealIdealDef_32 τ⁻¹ x) = x := by
  refine Prod.ext (smul_inv_smul τ x.1) ?_
  change τ * (τ⁻¹ * x.2 * τ⁻¹⁻¹) * τ⁻¹ = x.2
  group

def matrixLinearDef_72 (τ : Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) ≃ Ideal (𝓞 M) × Gal(M/K) where
  toFun := idealIdealDef_32 τ
  invFun := idealIdealDef_32 τ⁻¹
  left_inv := artin_galois_eq_of_ideal_lem_80 τ
  right_inv := artin_galois_eq_of_ideal_lem_48 τ

theorem artin_galois_mem_of_prime_spectrum_galois_lem [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {y : Ideal (𝓞 L) × Gal(L/K)} (τ : Gal(M/K)) {x : Ideal (𝓞 M) × Gal(M/K)}
    (hx : x ∈ idealPrimeSpectrumGaloisDef M v j y) :
    idealIdealDef_32 τ x ∈ idealPrimeSpectrumGaloisDef M v j (tensor_liouville_le_lem_2 L τ • y.1, tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  subst h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (τ • x.1).IsPrime
    exact (Ideal.IsPrime.smul_iff τ).2 h1
  · ext a
    change algebraMap (𝓞 K) (𝓞 M) a ∈ τ • x.1 ↔ a ∈ v.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, artin_galois_eq_lem_1238, ← h2, Ideal.mem_comap]
  · intro z
    change (τ * x.2 * τ⁻¹) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ τ • x.1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul]
    have hg : τ⁻¹ * (τ * x.2 * τ⁻¹) = x.2 * τ⁻¹ := by group
    rw [hg, mul_smul]
    exact h3 _
  · change (Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) (τ • x.1), tensor_liouville_le_lem_2 L (τ * x.2 * τ⁻¹)) =
      (tensor_liouville_le_lem_2 L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1, tensor_liouville_le_lem_2 L τ * tensor_liouville_le_lem_2 L x.2 * (tensor_liouville_le_lem_2 L τ)⁻¹)
    refine Prod.ext ?_ ?_
    · ext b
      change algebraMap (𝓞 L) (𝓞 M) b ∈ τ • x.1 ↔ b ∈ tensor_liouville_le_lem_2 L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_comap, ← map_inv, artin_galois_eq_of_galois_lem_16]
    · change tensor_liouville_le_lem_2 L (τ * x.2 * τ⁻¹) = tensor_liouville_le_lem_2 L τ * tensor_liouville_le_lem_2 L x.2 * (tensor_liouville_le_lem_2 L τ)⁻¹
      rw [map_mul, map_mul, map_inv]

end ArtinGaloisNs4

open ArtinGaloisNs4 in
theorem ncard_eq_of_prime_spectrum_galois_lem [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) (τ : Gal(M/K)) :
    (idealPrimeSpectrumGaloisDef M v j (tensor_liouville_le_lem_2 L τ • y.1, tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹)).ncard =
      (idealPrimeSpectrumGaloisDef M v j y).ncard := by
  have hS : idealPrimeSpectrumGaloisDef M v j y =
      matrixLinearDef_72 τ ⁻¹' idealPrimeSpectrumGaloisDef M v j (tensor_liouville_le_lem_2 L τ • y.1, tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹) := by
    ext x
    constructor
    · intro hx
      exact artin_galois_mem_of_prime_spectrum_galois_lem τ hx
    · intro hx
      have hx' : idealIdealDef_32 τ x ∈ idealPrimeSpectrumGaloisDef M v j (tensor_liouville_le_lem_2 L τ • y.1, tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹) := hx
      have h := artin_galois_mem_of_prime_spectrum_galois_lem τ⁻¹ hx'
      have hy : ((tensor_liouville_le_lem_2 L τ⁻¹ • (tensor_liouville_le_lem_2 L τ • y.1, tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹).1,
          tensor_liouville_le_lem_2 L τ⁻¹ * (tensor_liouville_le_lem_2 L τ • y.1, tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹).2 * (tensor_liouville_le_lem_2 L τ⁻¹)⁻¹) :
            Ideal (𝓞 L) × Gal(L/K)) = y := by
        rw [map_inv]
        refine Prod.ext (inv_smul_smul (tensor_liouville_le_lem_2 L τ) y.1) ?_
        change (tensor_liouville_le_lem_2 L τ)⁻¹ * (tensor_liouville_le_lem_2 L τ * y.2 * (tensor_liouville_le_lem_2 L τ)⁻¹) * (tensor_liouville_le_lem_2 L τ)⁻¹⁻¹ = y.2
        group
      rw [artin_galois_eq_of_ideal_lem_80, hy] at h
      exact h
  rw [hS, Set.ncard_preimage_of_injective_subset_range (matrixLinearDef_72 τ).injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600
