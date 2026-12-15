module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
namespace PolynomialRingsDedekindNs
open Polynomial IntermediateField

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])

abbrev artinGaloisDef_722 : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra

attribute [local instance] artinGaloisDef_722

theorem polynomial_rings_mem_lem_314 (a : k[X]) : ((algebraMap k[X] k⟮t⟯ a : k⟮t⟯) : K) = aeval t a :=
  AdjoinSimple.coe_aeval_gen_apply k t a

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (O : ValuationSubring K) (hk : IsArtinGaloisMemPred28 k K O) (hO : t ∈ O) (a : k[X]) :
    aeval t a ∈ O := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hO n)

theorem val_eq_lem_416 (hP : Irreducible P) (O : ValuationSubring K) (hO : IsPolynomialRingsEqPred4 k K t P O)
    (b : k[X]) (hb : ¬ P ∣ b) : O.valuation (aeval t b) = 1 := by
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).mpr hb
  have h1 : aeval t v * aeval t b = 1 - aeval t u * aeval t P := by
    rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, huv, map_one]
  have hlt : O.valuation (aeval t u * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 k t O hO.1 hO.2.1 u))) hO.2.2
  have h2 : O.valuation (aeval t v * aeval t b) = 1 := by
    rw [h1, Valuation.map_one_sub_of_lt _ hlt]
  have core_arithmetic_eq_lem_15176 := (O.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 k t O hO.1 hO.2.1 v)
  have hb' := (O.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 k t O hO.1 hO.2.1 b)
  rw [map_mul] at h2
  exact le_antisymm hb' (h2 ▸ mul_le_of_le_one_left' core_arithmetic_eq_lem_15176)

theorem artin_galois_mem_lem_1300 (R : Type*) [CommRing R] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ O) {x : K} (hx : IsIntegral R x) : x ∈ O := by
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have : IsIntegrallyClosedIn O.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (Subring.integralClosure_le_iff (T := O.toSubring)).mpr hR hx


variable [ht : Fact (Transcendental k t)] [hP : Fact (Irreducible P)]

theorem polynomial_rings_eq_lem_1014 : IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    have := congrArg (fun x : k⟮t⟯ => (x : K)) h
    simp only [polynomial_rings_mem_lem_314] at this
    exact (transcendental_iff_injective.mp ht.out) this
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by simpa [polynomial_rings_mem_lem_314] using hrs)⟩

attribute [local instance] polynomial_rings_eq_lem_1014

include hP in
theorem ideal_prime_ne_lem_18 : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).mpr hP.out.prime

attribute [local instance] ideal_prime_ne_lem_18

theorem ideal_le_lem_22 : (Ideal.span {P}).primeCompl ≤ nonZeroDivisors k[X] := fun _ hx =>
  mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hx (Ideal.zero_mem _))

abbrev localRing : Subalgebra k[X] k⟮t⟯ :=
  Localization.subalgebra.ofField k⟮t⟯ (Ideal.span {P}).primeCompl (ideal_le_lem_22 k P)

instance : IsLocalization.AtPrime (localRing k t P) (Ideal.span {P}) :=
  Localization.subalgebra.isLocalization_ofField _ _ _

instance : IsFractionRing (localRing k t P) k⟮t⟯ :=
  Localization.subalgebra.isFractionRing_ofField _ _ _

instance : IsDiscreteValuationRing (localRing k t P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := Ideal.span {P})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hP.out.ne_zero) _

theorem core_arithmetic_eq_lem_8772 (c : k[X]) (s : (Ideal.span {P}).primeCompl) :
    (((IsLocalization.mk' (localRing k t P) c s : localRing k t P) : k⟮t⟯) : K) =
      aeval t c / aeval t (s : k[X]) := by
  have h := IsLocalization.mk'_spec (localRing k t P) c s
  have h' := congrArg (fun x : localRing k t P => ((x : k⟮t⟯) : K)) h
  simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, Subalgebra.coe_algebraMap] at h'
  have hs : aeval t (s : k[X]) ≠ 0 := by
    intro h0
    exact s.2 (by rw [(transcendental_iff.mp ht.out) _ h0]; exact Ideal.zero_mem _)
  rw [eq_div_iff hs]
  simpa [polynomial_rings_mem_lem_314] using h'

theorem polynomial_rings_dvd_lem_60 (x : K) :
    (∃ a : localRing k t P, ((a : k⟮t⟯) : K) = x) ↔
      ∃ a b : k[X], ¬ P ∣ b ∧ x = aeval t a / aeval t b := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a
    refine ⟨c, s, fun h => s.2 (Ideal.mem_span_singleton.mpr h), core_arithmetic_eq_lem_8772 k t P c s⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : b ∈ (Ideal.span {P}).primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    exact ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, core_arithmetic_eq_lem_8772 k t P a _⟩


theorem polynomial_rings_eq_lem_6516 (a : localRing k t P) :
    algebraMap (localRing k t P) K a = ((a : k⟮t⟯) : K) := rfl

theorem polynomial_rings_mem_lem_592 (O : ValuationSubring K) (hO : IsPolynomialRingsEqPred4 k K t P O) (a : localRing k t P) :
    ((a : k⟮t⟯) : K) ∈ O := by
  obtain ⟨c, b, hb, hx⟩ := (polynomial_rings_dvd_lem_60 k t P _).mp ⟨a, rfl⟩
  rw [hx, div_eq_mul_inv]
  refine mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 k t O hO.1 hO.2.1 c) ((O.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, val_eq_lem_416 k t P hP.out O hO b hb, inv_one]

theorem polynomial_rings_prop_of_val_lem_12 (V : ValuationSubring K) (hA : ∀ a : localRing k t P, ((a : k⟮t⟯) : K) ∈ V)
    (hlt : V.valuation (aeval t P) < 1) : IsPolynomialRingsEqPred4 k K t P V := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [polynomial_rings_mem_lem_314] using hA (algebraMap k[X] _ a)
  exact ⟨fun c => by simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 (C c), by simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 X, hlt⟩


variable [FiniteDimensional k⟮t⟯ K]

theorem polynomial_rings_iff_lem_190 (x : K) : x ∈ IsAbsMemPred52 k K t P ↔ IsIntegral (localRing k t P) x := by
  refine ⟨fun hx => ?_, fun hint O hO => artin_galois_mem_lem_1300 _ O (polynomial_rings_mem_lem_592 k t P O hO) hint⟩
  by_contra hint
  have hxB : x ∉ (integralClosure (localRing k t P) K).toSubring := hint
  obtain ⟨V, h_prod_eq_hyp_14, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hA : ∀ a : localRing k t P, ((a : k⟮t⟯) : K) ∈ V := fun a =>
    h_prod_eq_hyp_14 ((integralClosure (localRing k t P) K).algebraMap_mem a)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [polynomial_rings_mem_lem_314] using hA (algebraMap k[X] _ a)
  have hk : IsArtinGaloisMemPred28 k K V := fun c => by simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 (C c)
  have htV : t ∈ V := by simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 X
  refine hxV (hx V ⟨hk, htV, ?_⟩)
  by_contra hlt
  have h1 : V.valuation (aeval t P) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (matrix_linear_eq_of_mvpoly_poly_lem_444 P)) (not_lt.mp hlt)
  refine hxV (artin_galois_mem_lem_1300 k⟮t⟯ V (fun e => ?_) (IsIntegral.of_finite k⟮t⟯ x))
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (e : K)).mp e.2
  change (e : K) ∈ V
  rw [hrs]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hs hP.out
  obtain ⟨a, ha⟩ := (polynomial_rings_dvd_lem_60 k t P (aeval t r / aeval t b)).mpr ⟨r, b, hb, rfl⟩
  rw [map_mul, map_pow, mul_comm, ← div_div, div_eq_mul_inv (aeval t r / aeval t b), ← ha]
  refine mul_mem (hA a) ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, map_pow, h1, one_pow, inv_one]

variable [CharZero k]

instance : Algebra.IsSeparable k⟮t⟯ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  infer_instance

instance : IsDedekindDomain (integralClosure (localRing k t P) K) :=
  integralClosure.isDedekindDomain (localRing k t P) k⟮t⟯ K

instance : IsFractionRing (integralClosure (localRing k t P) K) K :=
  integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K

instance : Module.Finite (localRing k t P) (integralClosure (localRing k t P) K) :=
  IsIntegralClosure.finite (localRing k t P) k⟮t⟯ K _



instance : Module.IsTorsionFree (localRing k t P) (integralClosure (localRing k t P) K) := by
  refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b h => ?_
  have h' := congrArg (fun x : integralClosure (localRing k t P) K => (x : K)) h
  exact Subtype.ext (Subtype.ext h')

end PolynomialRingsDedekindNs

section Dedekind
namespace PolynomialRingsDedekindNs
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]

theorem polynomial_rings_iff_of_ideal_prime_lem_8 {Q I : Ideal R} [hQ : Q.IsPrime] (h_ne_zero_hyp_604 : Q ≠ ⊥) (hI : I ≠ ⊥) (n : ℕ) :
    Q ^ n ∣ I ↔ n ≤ Multiset.count Q (normalizedFactors I) := by
  have hirr : Irreducible Q := (Ideal.prime_of_isPrime h_ne_zero_hyp_604 hQ).irreducible
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI, normalize_eq,
    Nat.cast_le]

theorem polynomial_rings_eq_of_ideal_prime_lem_6 {I J : Ideal R} (hI : I ≠ ⊥) (matrix_eq_zero_lem_168 : J ≠ ⊥)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ →
      Multiset.count Q (normalizedFactors I) = Multiset.count Q (normalizedFactors J)) : I = J := by
  have hf : normalizedFactors I = normalizedFactors J := by
    ext Q
    by_cases hQ : Q ∈ normalizedFactors I ∨ Q ∈ normalizedFactors J
    · have hp : Prime Q := by
        rcases hQ with hQ | hQ <;> exact prime_of_normalized_factor Q hQ
      exact h Q (Ideal.isPrime_of_prime hp) (by simpa using hp.ne_zero)
    · push Not at hQ
      rw [Multiset.count_eq_zero.mpr hQ.1, Multiset.count_eq_zero.mpr hQ.2]
  exact associated_iff_eq.mp ((prod_normalizedFactors hI).symm.trans
    (hf ▸ prod_normalizedFactors matrix_eq_zero_lem_168))

omit [DecidableEq (Ideal R)] in
theorem polynomial_rings_dvd_of_ideal_prime_lem {Q I : Ideal R} [hQ : Q.IsPrime] (h_ne_zero_hyp_604 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    ¬ Q ^ 2 ∣ I.radical := by
  rintro ⟨C, hC⟩
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have val_fld_5594 : C ≠ ⊥ := by rintro rfl; exact hR (by rw [hC, Ideal.mul_bot])
  have hle : Q * C ≤ I.radical := by
    intro x hx
    have hx2 : x ^ 2 ∈ I.radical := by
      have := Ideal.pow_mem_pow hx 2
      rw [mul_pow] at this
      rw [hC]
      exact Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) this
    have hx' : x ∈ I.radical.radical := ⟨2, hx2⟩
    rwa [Ideal.radical_idem] at hx'
  rw [hC, ← Ideal.dvd_iff_le, pow_two, mul_assoc] at hle
  have h_ne_zero_hyp_1238 : Q * C ≠ 0 := mul_ne_zero (by simpa using h_ne_zero_hyp_604) (by simpa using val_fld_5594)
  have h1 : Q * (Q * C) ∣ 1 * (Q * C) := by rwa [one_mul]
  exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right h_ne_zero_hyp_1238).mp h1)))

end PolynomialRingsDedekindNs
end Dedekind


namespace PolynomialRingsDedekindNs
open Polynomial IntermediateField UniqueFactorizationMonoid IsLocalRing nonZeroDivisors

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
  [Fact (Transcendental k t)] [Fact (Irreducible P)]

attribute [local instance] artinGaloisDef_722 polynomial_rings_eq_lem_1014 ideal_prime_ne_lem_18

abbrev mvpolyPolyDef_760 : integralClosure (localRing k t P) K :=
  algebraMap (localRing k t P) _ (algebraMap k[X] (localRing k t P) P)

theorem polynomial_rings_ne_zero_lem_286 : (mvpolyPolyDef_760 k t P : K) = aeval t P := by
  change algebraMap (localRing k t P) K (algebraMap k[X] _ P) = _
  rw [polynomial_rings_eq_lem_6516, Subalgebra.coe_algebraMap, polynomial_rings_mem_lem_314]

theorem polynomial_rings_ne_zero_lem_144 : mvpolyPolyDef_760 k t P ≠ 0 := by
  intro h
  have h' := congrArg (fun x : integralClosure (localRing k t P) K => (x : K)) h
  simp only [polynomial_rings_ne_zero_lem_286, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : Irreducible P).ne_zero ((transcendental_iff.mp Fact.out) _ h')

theorem ideal_eq_lem_6 :
    (maximalIdeal (localRing k t P)).map (algebraMap (localRing k t P) (integralClosure (localRing k t P) K)) =
      Ideal.span {mvpolyPolyDef_760 k t P} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {P}) (localRing k t P), Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

theorem ideal_le_of_prime_lem_4 (Q : Ideal (integralClosure (localRing k t P) K)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (maximalIdeal (localRing k t P)).map (algebraMap (localRing k t P) _) ≤ Q := by
  rw [Ideal.map_le_iff_le_comap]
  have coeff_ne_zero_of_val_lem : Q.comap (algebraMap (localRing k t P) (integralClosure (localRing k t P) K)) ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot (localRing k t P) hQ
  have : (Q.comap (algebraMap (localRing k t P) (integralClosure (localRing k t P) K))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance coeff_ne_zero_of_val_lem
  exact (IsLocalRing.eq_maximalIdeal this).ge

variable [FiniteDimensional k⟮t⟯ K] [CharZero k]

abbrev idealDef_36 : Algebra ℚ (localRing k t P) :=
  ((algebraMap k[X] (localRing k t P)).comp (C.comp (algebraMap ℚ k))).toAlgebra

theorem ideal_ne_lem_34 :
    differentIdeal (localRing k t P) (integralClosure (localRing k t P) K) ≠ ⊥ := by
  rw [Ne, ← FractionalIdeal.coeIdeal_inj (K := K),
    coeIdeal_differentIdeal (localRing k t P) k⟮t⟯ K, FractionalIdeal.coeIdeal_bot]
  simp

theorem ideal_eq_lem_104 (hT : IdealPrimeStruct44) :
    differentIdeal (localRing k t P) (integralClosure (localRing k t P) K) *
      ((maximalIdeal (localRing k t P)).map (algebraMap (localRing k t P) _)).radical =
      (maximalIdeal (localRing k t P)).map (algebraMap (localRing k t P) _) := by
  classical
  let _ := idealDef_36 k t P
  set I := (maximalIdeal (localRing k t P)).map
    (algebraMap (localRing k t P) (integralClosure (localRing k t P) K)) with h_step_hyp_26416
  set D := differentIdeal (localRing k t P) (integralClosure (localRing k t P) K)
  have hp : maximalIdeal (localRing k t P) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hI : I ≠ ⊥ := by
    rw [h_step_hyp_26416, ideal_eq_lem_6, Ne, Ideal.span_singleton_eq_bot]
    exact polynomial_rings_ne_zero_lem_144 k t P
  have hD : D ≠ ⊥ := ideal_ne_lem_34 k t P
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have h_le_hyp_866 : D * I.radical ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  refine polynomial_rings_eq_of_ideal_prime_lem_6 h_le_hyp_866 hI fun Q hQ h_ne_zero_hyp_604 => ?_
  rw [normalizedFactors_mul hD hR, Multiset.count_add]
  have h_lt_hyp_1592 : I ≤ Q := ideal_le_of_prime_lem_4 k t P Q h_ne_zero_hyp_604
  set e := Multiset.count Q (normalizedFactors I)
  have he1 : 1 ≤ e := (polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hI 1).mp (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr h_lt_hyp_1592)
  have hdvd : Q ^ e ∣ I := (polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hI e).mpr le_rfl
  have h_dvd_hyp_104 : ¬ Q ^ (e + 1) ∣ I := fun h => by
    have := (polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hI _).mp h
    omega
  have hD1 : e - 1 ≤ Multiset.count Q (normalizedFactors D) :=
    (polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hD _).mp (pow_sub_one_dvd_differentIdeal_aux (localRing k t P) k⟮t⟯ K Q
      (by omega) hp hdvd)
  have val_fld_5152 : Multiset.count Q (normalizedFactors D) < e := by
    by_contra h
    exact hT _ _ _ Q e hp (by omega) hdvd h_dvd_hyp_104 ((polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hD e).mpr (by omega))
  have hR1 : 1 ≤ Multiset.count Q (normalizedFactors I.radical) :=
    (polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hR 1).mp (by rw [pow_one, Ideal.dvd_iff_le]; exact hQ.radical_le_iff.mpr h_lt_hyp_1592)
  have h_le_hyp_668 : Multiset.count Q (normalizedFactors I.radical) < 2 := by
    by_contra h
    exact polynomial_rings_dvd_of_ideal_prime_lem h_ne_zero_hyp_604 hI ((polynomial_rings_iff_of_ideal_prime_lem_8 h_ne_zero_hyp_604 hR 2).mpr (by omega))
  omega


omit [CharZero k] in
theorem val_lt_of_ideal_lem (y : K) :
    (∃ r ∈ ((maximalIdeal (localRing k t P)).map
        (algebraMap (localRing k t P) (integralClosure (localRing k t P) K))).radical, (r : K) = y) ↔
      ∀ O : ValuationSubring K, IsPolynomialRingsEqPred4 k K t P O → y ∈ O ∧ O.valuation y < 1 := by
  rw [ideal_eq_lem_6]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩ O hO
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    have h_mem_hyp_3644 : (r : K) ∈ O := (polynomial_rings_iff_lem_190 k t P _).mpr r.2 O hO
    have h_mem_hyp_2236 : (c : K) ∈ O := (polynomial_rings_iff_lem_190 k t P _).mpr c.2 O hO
    refine ⟨h_mem_hyp_3644, lt_of_not_ge fun IsSumExistsPred28 => ?_⟩
    have h1 : O.valuation r = 1 := le_antisymm ((O.valuation_le_one_iff _).mpr h_mem_hyp_3644) IsSumExistsPred28
    have h2 := congrArg (fun x : integralClosure (localRing k t P) K => O.valuation (x : K)) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, polynomial_rings_ne_zero_lem_286, map_mul, map_pow, h1,
      one_pow] at h2
    have h3 : O.valuation (c : K) * O.valuation (aeval t P) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr h_mem_hyp_2236)) hO.2.2
    exact h3.ne h2
  · intro h
    have h_mem_hyp_1420 : IsIntegral (localRing k t P) y := (polynomial_rings_iff_lem_190 k t P y).mp fun O hO => (h O hO).1
    refine ⟨⟨y, h_mem_hyp_1420⟩, ?_, rfl⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    by_contra h_step_hyp_55972
    let ComplexAnalyticNs18 := (integralClosure (localRing k t P) K).toSubring
    let Q' : Ideal ComplexAnalyticNs18 := Q
    have : Q'.IsPrime := hQ
    obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime ComplexAnalyticNs18 Q')
    obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.mp hV
    have h_prod_eq_hyp_14 : ∀ x ∈ integralClosure (localRing k t P) K, x ∈ V := fun x hx =>
      hsub (LocalSubring.le_ofPrime ComplexAnalyticNs18 Q' (show x ∈ ComplexAnalyticNs18 from hx))
    have hPQ : mvpolyPolyDef_760 k t P ∈ Q := hIQ (Ideal.mem_span_singleton_self _)
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime ComplexAnalyticNs18 Q').toSubring Q' (mvpolyPolyDef_760 k t P : ComplexAnalyticNs18)).mpr hPQ
    have h_dvd_hyp_170 : V.valuation (aeval t P) < 1 := by
      rw [← polynomial_rings_ne_zero_lem_286]
      refine (V.valuation_lt_one_iff ⟨_, h_prod_eq_hyp_14 _ (mvpolyPolyDef_760 k t P).2⟩).mp fun hu => ?_
      exact hmax (hloc.map_nonunit _ hu)
    have hO := polynomial_rings_prop_of_val_lem_12 k t P V (fun a => h_prod_eq_hyp_14 _ ((integralClosure _ K).algebraMap_mem a)) h_dvd_hyp_170
    have hunit := IsLocalization.map_units (LocalSubring.ofPrime ComplexAnalyticNs18 Q').toSubring
      (⟨(⟨y, h_mem_hyp_1420⟩ : ComplexAnalyticNs18), h_step_hyp_55972⟩ : Q'.primeCompl)
    have h_le_hyp_6386 : IsUnit (⟨y, h_prod_eq_hyp_14 _ h_mem_hyp_1420⟩ : V) := hunit.map (Subring.inclusion hsub)
    exact ((V.valuation_eq_one_iff _).mp h_le_hyp_6386).not_lt (h V hO).2


theorem prime_spectrum_ideal_val_iff_lem_2 (hT : IdealPrimeStruct44) (s : K) :
    s ∈ FractionalIdeal.dual (localRing k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localRing k t P) K)⁰ K) ↔
      ∃ r ∈ ((maximalIdeal (localRing k t P)).map
        (algebraMap (localRing k t P) (integralClosure (localRing k t P) K))).radical,
          (r : K) = s * aeval t P := by
  set R := ((maximalIdeal (localRing k t P)).map
    (algebraMap (localRing k t P) (integralClosure (localRing k t P) K))).radical
  set D := differentIdeal (localRing k t P) (integralClosure (localRing k t P) K)
  have hP0 : aeval t P ≠ 0 := by rw [← polynomial_rings_ne_zero_lem_286]; exact_mod_cast polynomial_rings_ne_zero_lem_144 k t P
  have h_sum_hyp_218 : FractionalIdeal.dual (localRing k t P) k⟮t⟯
      (1 : FractionalIdeal (integralClosure (localRing k t P) K)⁰ K) = (D : FractionalIdeal _ K)⁻¹ := by
    rw [coeIdeal_differentIdeal (localRing k t P) k⟮t⟯ K, inv_inv]
  have hmul : (D : FractionalIdeal (integralClosure (localRing k t P) K)⁰ K) * (R : FractionalIdeal _ K) =
      FractionalIdeal.spanSingleton _ (aeval t P) := by
    rw [← FractionalIdeal.coeIdeal_mul, ideal_eq_lem_104 k t P hT, ideal_eq_lem_6,
      FractionalIdeal.coeIdeal_span_singleton, ← polynomial_rings_ne_zero_lem_286]
    rfl
  have hinv : (D : FractionalIdeal (integralClosure (localRing k t P) K)⁰ K)⁻¹ =
      FractionalIdeal.spanSingleton _ (aeval t P)⁻¹ * (R : FractionalIdeal _ K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, hmul, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hP0,
      FractionalIdeal.spanSingleton_one]
  rw [h_sum_hyp_218, hinv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨r, hr, by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]; rfl⟩
  · rintro ⟨r, hr, hrs⟩
    refine ⟨r, (FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩, ?_⟩
    change s = (aeval t P)⁻¹ * (r : K)
    rw [hrs, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

end PolynomialRingsDedekindNs

open Polynomial IntermediateField nonZeroDivisors PolynomialRingsDedekindNs in
theorem polynomial_rings_eq_lem_738 : PolynomialRingsDedekindNs := by
  intro hT hU k K _ _ _ _ t P ht hfd hP s
  have : Fact (Transcendental k t) := ⟨ht⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ := artinGaloisDef_722 k t
  have hL : (∀ x ∈ IsAbsMemPred52 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧
      (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      s ∈ FractionalIdeal.dual (localRing k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localRing k t P) K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨c, hc⟩ := (polynomial_rings_dvd_lem_60 k t P _).mpr
        (h b ((polynomial_rings_iff_lem_190 k t P _).mpr b.2))
      exact ⟨c, Subtype.ext hc⟩
    · intro h x hx
      obtain ⟨c, hc⟩ := h (algebraMap (integralClosure (localRing k t P) K) K
        ⟨x, (polynomial_rings_iff_lem_190 k t P x).mp hx⟩) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
      exact (polynomial_rings_dvd_lem_60 k t P _).mp ⟨c, congrArg (fun e : k⟮t⟯ => (e : K)) hc⟩
  rw [hL, prime_spectrum_ideal_val_iff_lem_2 k t P hT s, val_lt_of_ideal_lem k t P]
  refine forall₂_congr fun O hO => ⟨fun ⟨hy, hlt⟩ π hπ => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := (hπ.2.2 _ hy).mp hlt
    rwa [hyz, mul_div_cancel_left₀ _ hπ.2.1]
  · have hP0 : aeval t P ≠ 0 := fun h0 => hP.ne_zero ((transcendental_iff.mp ht) _ h0)
    have hout : (aeval t P)⁻¹ ∉ O := fun core_arithmetic_prop_lem_2620 => by
      have h1 := mul_le_of_le_one_left' (b := O.valuation (aeval t P)⁻¹)
        (a := O.valuation (aeval t P)) ((O.valuation_le_one_iff _).mpr core_arithmetic_prop_lem_2620)
      rw [← map_mul, inv_mul_cancel₀ hP0, map_one] at h1
      exact (lt_of_le_of_lt h1 hO.2.2).false
    obtain ⟨π, hπ⟩ := hU k K t ht hfd O hO.1 ⟨_, hout⟩
    have h1 := h π hπ
    have hy : s * aeval t P = π * (s * aeval t P / π) := (mul_div_cancel₀ _ hπ.2.1).symm
    have h_mem_hyp_2612 : s * aeval t P ∈ O := hy ▸ mul_mem hπ.1 h1
    exact ⟨h_mem_hyp_2612, (hπ.2.2 _ h_mem_hyp_2612).mpr ⟨_, h1, hy⟩⟩

end Arithmetic2.CoreArithmeticNs3454
