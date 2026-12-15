import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

namespace ArtinGaloisNs578

open IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def IsPolynomialRingsLePred (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal)

def polynomialRingsDef_1234 (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

lemma fin_place_ideal_lt_lem (w : FinitePlace E) : 0 < polynomialRingsDef_1234 (F := F) w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))

lemma artin_galois_eq_of_fin_place_lem_4 (w : FinitePlace E) (a : F) :
    w (algebraMap F E a) = IsPolynomialRingsLePred w a ^ polynomialRingsDef_1234 (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver
      (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal) w.maximalIdeal a
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq] at h
  rw [h]
  rfl

def primeSpectrumFinPlaceIdealDef (l : FinitePlace F) (q : l.maximalIdeal.asIdeal.primesOver (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver l.maximalIdeal.ne_bot q.2⟩

def InjSurjStruct (l : FinitePlace F) : Finset (FinitePlace E) :=
  Finset.univ.image fun q => FinitePlace.mk (primeSpectrumFinPlaceIdealDef (E := E) l q)

lemma core_arithmetic_iff_lem_680 (l : FinitePlace F) (w : FinitePlace E) :
    w ∈ InjSurjStruct l ↔ IsPolynomialRingsLePred w = l := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    have h2 := q.2.2
    unfold IsPolynomialRingsLePred
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk]
    ext1
    exact (Ideal.over_def q.1 l.maximalIdeal.asIdeal).symm
  · intro hw
    have h1 : w.maximalIdeal.asIdeal.under (𝓞 F) = l.maximalIdeal.asIdeal := by
      rw [← hw]
      unfold IsPolynomialRingsLePred
      rw [FinitePlace.maximalIdeal_mk]
      rfl
    refine Finset.mem_image.mpr ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, ⟨h1.symm⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk]
    rfl

lemma fin_place_finrank_log_ne_zero_lem (l : FinitePlace F) :
    ∑ w ∈ InjSurjStruct (E := E) l, polynomialRingsDef_1234 (F := F) w = finrank F E := by
  unfold InjSurjStruct
  rw [Finset.sum_image]
  · have key := Ideal.sum_ramification_inertia_eq_finrank l.maximalIdeal.asIdeal (𝓞 E)
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at key
    rw [← key]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold polynomialRingsDef_1234
    rw [FinitePlace.maximalIdeal_mk]
    rfl
  · intro q _ q' _ h
    rw [FinitePlace.mk_eq_iff] at h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

end ArtinGaloisNs578

theorem artin_galois_eq_lem_2740 : ArtinGaloisNs578 := by
  intro F E _ _ _ _ _
  exact ⟨ArtinGaloisNs578.IsPolynomialRingsLePred, ArtinGaloisNs578.polynomialRingsDef_1234, ArtinGaloisNs578.fin_place_ideal_lt_lem, ArtinGaloisNs578.artin_galois_eq_of_fin_place_lem_4,
    fun l => ⟨ArtinGaloisNs578.InjSurjStruct l, ArtinGaloisNs578.core_arithmetic_iff_lem_680 l, ArtinGaloisNs578.fin_place_finrank_log_ne_zero_lem l⟩⟩

end Arithmetic2.Parshin.WittSubspaceNs2
