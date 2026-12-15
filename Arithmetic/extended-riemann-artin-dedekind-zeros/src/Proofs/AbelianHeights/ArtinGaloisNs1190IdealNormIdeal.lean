module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs1190

open NumberField IsDedekindDomain

namespace AbelianHeightsNs84

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_32 (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Ideal.quotientEquiv v.asIdeal
    (Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)})
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (Rat.HeightOneSpectrum.span_natGenerator v)).toEquiv.trans
    (Int.quotientSpanNatEquivZMod _).toEquiv)).trans (Nat.card_zmod _)

end AbelianHeightsNs84

open AbelianHeightsNs84

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_20 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_32]
  exact Rat.HeightOneSpectrum.prime_natGenerator v

theorem prime_spectrum_ideal_norm_eq_of_inj_lem :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v w h
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  apply Subtype.ext
  change Rat.HeightOneSpectrum.natGenerator v = Rat.HeightOneSpectrum.natGenerator w
  rw [← ideal_norm_ideal_eq_of_prime_spectrum_lem_32, ← ideal_norm_ideal_eq_of_prime_spectrum_lem_32]
  exact h

theorem prime_spectrum_ideal_norm_eq_of_prime_lem {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal = p := by
  refine ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩, ?_⟩
  rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_32]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

theorem ideal_norm_ideal_le_of_fin_place_lem_14 {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem prime_spectrum_ideal_norm_ideal_dvd_lem_2 (M : Type) [Field M] [NumberField M] :
    {v : HeightOneSpectrum (𝓞 ℚ) | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M}.Finite := by
  have hd : discr M ≠ 0 := discr_ne_zero M
  have hs : {n : ℕ | (n : ℤ) ∣ discr M}.Finite := by
    refine (Set.finite_Iic (discr M).natAbs).subset fun n hn => ?_
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd.mp hn)
  exact hs.preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal)
    prime_spectrum_ideal_norm_eq_of_inj_lem.injOn

theorem abs_finite_lem_12 {K : Type} [Field K] [NumberField K] {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB : B.Finite) :
    {w : HeightOneSpectrum (𝓞 K) |
      ∃ v ∈ B, w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal}.Finite := by
  refine (hB.biUnion fun v _ => Ideal.finite_factors (I := Ideal.span
    {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K)}) ?_).subset ?_
  · rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact (ideal_norm_ideal_eq_of_prime_spectrum_lem_20 v).ne_zero
  · rintro w ⟨v, core_arithmetic_eq_lem_15176, hw⟩
    refine Set.mem_biUnion core_arithmetic_eq_lem_15176 ?_
    have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) :=
      hw ▸ Ideal.absNorm_mem v.asIdeal
    rw [Ideal.mem_comap, map_natCast] at hmem
    exact Ideal.dvd_span_singleton.mpr hmem

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs1190
