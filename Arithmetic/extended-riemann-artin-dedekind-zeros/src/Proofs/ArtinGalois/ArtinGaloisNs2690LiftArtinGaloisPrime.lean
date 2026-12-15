module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs2690

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artin_galois_prop_of_prime_spectrum_lem_22 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (IsPrimeSpectrumIdealPrimeMemPred (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem abs_finite_lem_12 (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v core_arithmetic_eq_lem_15176
    exact ⟨v.isPrime, ⟨core_arithmetic_eq_lem_15176.symm⟩⟩

theorem combinatorics_graph_mem_lem [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      IsPrimeSpectrumIdealPrimeMemPred (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def artinGaloisDef_978 (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem artin_galois_mem_lem_298 (h : Gal(M/K)) : artinGaloisDef_978 h ∈ artinGaloisDef_436 K M := fun x => h.commutes x

theorem artin_galois_eq_lem_6082 (h : Gal(M/K)) : artinGaloisDef_1096 ⟨artinGaloisDef_978 h, artin_galois_mem_lem_298 h⟩ = h := by
  ext; rfl

theorem artin_galois_eq_lem_1776 (g : artinGaloisDef_436 K M) : artinGaloisDef_978 (artinGaloisDef_1096 g) = g := by
  ext; rfl

theorem artin_galois_eq_lem_282 (h : Gal(M/K)) (y : 𝓞 M) : artinGaloisDef_978 h • y = h • y :=
  RingOfIntegers.ext rfl

theorem galois_finrank_card_eq_lem (g : artinGaloisDef_436 K M) (y : 𝓞 M) : artinGaloisDef_1096 g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem galois_finrank_bij_eq_lem [IsGalois K M] : Nat.card (artinGaloisDef_436 K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective artinGaloisDef_1096 ⟨fun a b hab => ?_, fun h =>
    ⟨⟨artinGaloisDef_978 h, artin_galois_mem_lem_298 h⟩, artin_galois_eq_lem_6082 h⟩⟩)
  apply Subtype.ext
  rw [← artin_galois_eq_lem_1776 a, ← artin_galois_eq_lem_1776 b, hab]

theorem artin_galois_eq_lem_4 :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem prime_spectrum_ideal_norm_ideal_le_lem_32 (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs2690
