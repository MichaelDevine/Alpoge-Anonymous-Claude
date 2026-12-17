module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly9
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
namespace AuxNs2927
open Polynomial IntermediateField

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])

abbrev polyAevalDef_13 : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra

attribute [local instance] polyAevalDef_13

theorem poly_alg_hom_eq_lem_37 (a : k[X]) : ((algebraMap k[X] k⟮t⟯ a : k⟮t⟯) : K) = aeval t a :=
  AdjoinSimple.coe_aeval_gen_apply k t a

theorem aux_sym_8037 (O : ValuationSubring K) (hk : algHomDef_96 k K O) (hO : t ∈ O) (a : k[X]) :
    aeval t a ∈ O := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hO n)

theorem aux_eq_lem_15137 (hP : Irreducible P) (O : ValuationSubring K) (hO : aux_decl_277 k K t P O)
    (b : k[X]) (hb : ¬ P ∣ b) : O.valuation (aeval t b) = 1 := by
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).mpr hb
  have h1 : aeval t v * aeval t b = 1 - aeval t u * aeval t P := by
    rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, huv, map_one]
  have hlt : O.valuation (aeval t u * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).mpr (aux_sym_8037 k t O hO.1 hO.2.1 u))) hO.2.2
  have h2 : O.valuation (aeval t v * aeval t b) = 1 := by
    rw [h1, Valuation.map_one_sub_of_lt _ hlt]
  have aux_sym_6589 := (O.valuation_le_one_iff _).mpr (aux_sym_8037 k t O hO.1 hO.2.1 v)
  have hb' := (O.valuation_le_one_iff _).mpr (aux_sym_8037 k t O hO.1 hO.2.1 b)
  rw [map_mul] at h2
  exact le_antisymm hb' (h2 ▸ mul_le_of_le_one_left' aux_sym_6589)

theorem aux_sym_10156 (R : Type*) [CommRing R] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ O) {x : K} (hx : IsIntegral R x) : x ∈ O := by
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have : IsIntegrallyClosedIn O.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (Subring.integralClosure_le_iff (T := O.toSubring)).mpr hR hx


variable [ht : Fact (Transcendental k t)] [hP : Fact (Irreducible P)]

theorem poly_lem_28 : IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    have := congrArg (fun x : k⟮t⟯ => (x : K)) h
    simp only [poly_alg_hom_eq_lem_37] at this
    exact (transcendental_iff_injective.mp ht.out) this
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by simpa [poly_alg_hom_eq_lem_37] using hrs)⟩

attribute [local instance] poly_lem_28

include hP in
theorem ideal_lem_23 : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).mpr hP.out.prime

attribute [local instance] ideal_lem_23

theorem poly_ideal_le_lem : (Ideal.span {P}).primeCompl ≤ nonZeroDivisors k[X] := fun _ hx =>
  mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hx (Ideal.zero_mem _))

abbrev aux_sym_5398 : Subalgebra k[X] k⟮t⟯ :=
  Localization.subalgebra.ofField k⟮t⟯ (Ideal.span {P}).primeCompl (poly_ideal_le_lem k P)

instance : IsLocalization.AtPrime (aux_sym_5398 k t P) (Ideal.span {P}) :=
  Localization.subalgebra.isLocalization_ofField _ _ _

instance : IsFractionRing (aux_sym_5398 k t P) k⟮t⟯ :=
  Localization.subalgebra.isFractionRing_ofField _ _ _

instance : IsDiscreteValuationRing (aux_sym_5398 k t P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := Ideal.span {P})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hP.out.ne_zero) _

theorem aux_lem_11400 (c : k[X]) (s : (Ideal.span {P}).primeCompl) :
    (((IsLocalization.mk' (aux_sym_5398 k t P) c s : aux_sym_5398 k t P) : k⟮t⟯) : K) =
      aeval t c / aeval t (s : k[X]) := by
  have h := IsLocalization.mk'_spec (aux_sym_5398 k t P) c s
  have h' := congrArg (fun x : aux_sym_5398 k t P => ((x : k⟮t⟯) : K)) h
  simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, Subalgebra.coe_algebraMap] at h'
  have hs : aeval t (s : k[X]) ≠ 0 := by
    intro h0
    exact s.2 (by rw [(transcendental_iff.mp ht.out) _ h0]; exact Ideal.zero_mem _)
  rw [eq_div_iff hs]
  simpa [poly_alg_hom_eq_lem_37] using h'

theorem poly_aeval_iff_lem_7 (x : K) :
    (∃ a : aux_sym_5398 k t P, ((a : k⟮t⟯) : K) = x) ↔
      ∃ a b : k[X], ¬ P ∣ b ∧ x = aeval t a / aeval t b := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a
    refine ⟨c, s, fun h => s.2 (Ideal.mem_span_singleton.mpr h), aux_lem_11400 k t P c s⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : b ∈ (Ideal.span {P}).primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    exact ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, aux_lem_11400 k t P a _⟩


theorem alg_hom_eq_lem_366 (a : aux_sym_5398 k t P) :
    algebraMap (aux_sym_5398 k t P) K a = ((a : k⟮t⟯) : K) := rfl

theorem aux_mem_lem_2555 (O : ValuationSubring K) (hO : aux_decl_277 k K t P O) (a : aux_sym_5398 k t P) :
    ((a : k⟮t⟯) : K) ∈ O := by
  obtain ⟨c, b, hb, hx⟩ := (poly_aeval_iff_lem_7 k t P _).mp ⟨a, rfl⟩
  rw [hx, div_eq_mul_inv]
  refine mul_mem (aux_sym_8037 k t O hO.1 hO.2.1 c) ((O.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, aux_eq_lem_15137 k t P hP.out O hO b hb, inv_one]

theorem of_aeval_lem_7 (V : ValuationSubring K) (hA : ∀ a : aux_sym_5398 k t P, ((a : k⟮t⟯) : K) ∈ V)
    (hlt : V.valuation (aeval t P) < 1) : aux_decl_277 k K t P V := by
  have aux_sym_8159 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [poly_alg_hom_eq_lem_37] using hA (algebraMap k[X] _ a)
  exact ⟨fun c => by simpa using aux_sym_8159 (C c), by simpa using aux_sym_8159 X, hlt⟩


variable [FiniteDimensional k⟮t⟯ K]

theorem aux_iff_lem_745 (x : K) : x ∈ polyDef_201 k K t P ↔ IsIntegral (aux_sym_5398 k t P) x := by
  refine ⟨fun hx => ?_, fun hint O hO => aux_sym_10156 _ O (aux_mem_lem_2555 k t P O hO) hint⟩
  by_contra hint
  have hxB : x ∉ (integralClosure (aux_sym_5398 k t P) K).toSubring := hint
  obtain ⟨V, h_step_36524, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hA : ∀ a : aux_sym_5398 k t P, ((a : k⟮t⟯) : K) ∈ V := fun a =>
    h_step_36524 ((integralClosure (aux_sym_5398 k t P) K).algebraMap_mem a)
  have aux_sym_8159 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [poly_alg_hom_eq_lem_37] using hA (algebraMap k[X] _ a)
  have hk : algHomDef_96 k K V := fun c => by simpa using aux_sym_8159 (C c)
  have htV : t ∈ V := by simpa using aux_sym_8159 X
  refine hxV (hx V ⟨hk, htV, ?_⟩)
  by_contra hlt
  have h1 : V.valuation (aeval t P) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (aux_sym_8159 P)) (not_lt.mp hlt)
  refine hxV (aux_sym_10156 k⟮t⟯ V (fun e => ?_) (IsIntegral.of_finite k⟮t⟯ x))
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (e : K)).mp e.2
  change (e : K) ∈ V
  rw [hrs]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hs hP.out
  obtain ⟨a, ha⟩ := (poly_aeval_iff_lem_7 k t P (aeval t r / aeval t b)).mpr ⟨r, b, hb, rfl⟩
  rw [map_mul, map_pow, mul_comm, ← div_div, div_eq_mul_inv (aeval t r / aeval t b), ← ha]
  refine mul_mem (hA a) ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, map_pow, h1, one_pow, inv_one]

variable [CharZero k]

instance : Algebra.IsSeparable k⟮t⟯ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  infer_instance

instance : IsDedekindDomain (integralClosure (aux_sym_5398 k t P) K) :=
  integralClosure.isDedekindDomain (aux_sym_5398 k t P) k⟮t⟯ K

instance : IsFractionRing (integralClosure (aux_sym_5398 k t P) K) K :=
  integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K

instance : Module.Finite (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K) :=
  IsIntegralClosure.finite (aux_sym_5398 k t P) k⟮t⟯ K _



instance : Module.IsTorsionFree (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K) := by
  refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b h => ?_
  have h' := congrArg (fun x : integralClosure (aux_sym_5398 k t P) K => (x : K)) h
  exact Subtype.ext (Subtype.ext h')

end AuxNs2927

section Dedekind
namespace AuxNs2927
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]

theorem iff_of_ideal_lem_24 {Q I : Ideal R} [hQ : Q.IsPrime] (h_step_17208 : Q ≠ ⊥) (hI : I ≠ ⊥) (n : ℕ) :
    Q ^ n ∣ I ↔ n ≤ Multiset.count Q (normalizedFactors I) := by
  have hirr : Irreducible Q := (Ideal.prime_of_isPrime h_step_17208 hQ).irreducible
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI, normalize_eq,
    Nat.cast_le]

theorem eq_of_ideal_multiset_lem_2 {I J : Ideal R} (hI : I ≠ ⊥) (aux_sym_5952 : J ≠ ⊥)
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
    (hf ▸ prod_normalizedFactors aux_sym_5952))

omit [DecidableEq (Ideal R)] in
theorem of_ideal_lem_97 {Q I : Ideal R} [hQ : Q.IsPrime] (h_step_17208 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    ¬ Q ^ 2 ∣ I.radical := by
  rintro ⟨C, hC⟩
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have aux_sym_9176 : C ≠ ⊥ := by rintro rfl; exact hR (by rw [hC, Ideal.mul_bot])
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
  have h_step_34479 : Q * C ≠ 0 := mul_ne_zero (by simpa using h_step_17208) (by simpa using aux_sym_9176)
  have h1 : Q * (Q * C) ∣ 1 * (Q * C) := by rwa [one_mul]
  exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right h_step_34479).mp h1)))

end AuxNs2927
end Dedekind


namespace AuxNs2927
open Polynomial IntermediateField UniqueFactorizationMonoid IsLocalRing nonZeroDivisors

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
  [Fact (Transcendental k t)] [Fact (Irreducible P)]

attribute [local instance] polyAevalDef_13 poly_lem_28 ideal_lem_23

abbrev auxDef_7016 : integralClosure (aux_sym_5398 k t P) K :=
  algebraMap (aux_sym_5398 k t P) _ (algebraMap k[X] (aux_sym_5398 k t P) P)

theorem aeval_eq_lem_104 : (auxDef_7016 k t P : K) = aeval t P := by
  change algebraMap (aux_sym_5398 k t P) K (algebraMap k[X] _ P) = _
  rw [alg_hom_eq_lem_366, Subalgebra.coe_algebraMap, poly_alg_hom_eq_lem_37]

theorem aux_ne_zero_lem_303 : auxDef_7016 k t P ≠ 0 := by
  intro h
  have h' := congrArg (fun x : integralClosure (aux_sym_5398 k t P) K => (x : K)) h
  simp only [aeval_eq_lem_104, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : Irreducible P).ne_zero ((transcendental_iff.mp Fact.out) _ h')

theorem alg_hom_lem_6 :
    (maximalIdeal (aux_sym_5398 k t P)).map (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K)) =
      Ideal.span {auxDef_7016 k t P} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {P}) (aux_sym_5398 k t P), Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

theorem alg_hom_le_of_ideal_lem_3 (Q : Ideal (integralClosure (aux_sym_5398 k t P) K)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (maximalIdeal (aux_sym_5398 k t P)).map (algebraMap (aux_sym_5398 k t P) _) ≤ Q := by
  rw [Ideal.map_le_iff_le_comap]
  have aux_sym_8036 : Q.comap (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K)) ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot (aux_sym_5398 k t P) hQ
  have : (Q.comap (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance aux_sym_8036
  exact (IsLocalRing.eq_maximalIdeal this).ge

variable [FiniteDimensional k⟮t⟯ K] [CharZero k]

abbrev polyAlgHomDef_2 : Algebra ℚ (aux_sym_5398 k t P) :=
  ((algebraMap k[X] (aux_sym_5398 k t P)).comp (C.comp (algebraMap ℚ k))).toAlgebra

theorem aux_ne_lem_185 :
    differentIdeal (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K) ≠ ⊥ := by
  rw [Ne, ← FractionalIdeal.coeIdeal_inj (K := K),
    coeIdeal_differentIdeal (aux_sym_5398 k t P) k⟮t⟯ K, FractionalIdeal.coeIdeal_bot]
  simp

theorem alg_hom_lem_48 (hT : idealAlgHomDef_8) :
    differentIdeal (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K) *
      ((maximalIdeal (aux_sym_5398 k t P)).map (algebraMap (aux_sym_5398 k t P) _)).radical =
      (maximalIdeal (aux_sym_5398 k t P)).map (algebraMap (aux_sym_5398 k t P) _) := by
  classical
  let _ := polyAlgHomDef_2 k t P
  set I := (maximalIdeal (aux_sym_5398 k t P)).map
    (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K)) with h_step_23368
  set D := differentIdeal (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K)
  have hp : maximalIdeal (aux_sym_5398 k t P) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hI : I ≠ ⊥ := by
    rw [h_step_23368, alg_hom_lem_6, Ne, Ideal.span_singleton_eq_bot]
    exact aux_ne_zero_lem_303 k t P
  have hD : D ≠ ⊥ := aux_ne_lem_185 k t P
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have h_step_3064 : D * I.radical ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  refine eq_of_ideal_multiset_lem_2 h_step_3064 hI fun Q hQ h_step_17208 => ?_
  rw [normalizedFactors_mul hD hR, Multiset.count_add]
  have h_step_38780 : I ≤ Q := alg_hom_le_of_ideal_lem_3 k t P Q h_step_17208
  set e := Multiset.count Q (normalizedFactors I)
  have he1 : 1 ≤ e := (iff_of_ideal_lem_24 h_step_17208 hI 1).mp (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr h_step_38780)
  have hdvd : Q ^ e ∣ I := (iff_of_ideal_lem_24 h_step_17208 hI e).mpr le_rfl
  have h_step_22107 : ¬ Q ^ (e + 1) ∣ I := fun h => by
    have := (iff_of_ideal_lem_24 h_step_17208 hI _).mp h
    omega
  have hD1 : e - 1 ≤ Multiset.count Q (normalizedFactors D) :=
    (iff_of_ideal_lem_24 h_step_17208 hD _).mp (pow_sub_one_dvd_differentIdeal_aux (aux_sym_5398 k t P) k⟮t⟯ K Q
      (by omega) hp hdvd)
  have aux_sym_8433 : Multiset.count Q (normalizedFactors D) < e := by
    by_contra h
    exact hT _ _ _ Q e hp (by omega) hdvd h_step_22107 ((iff_of_ideal_lem_24 h_step_17208 hD e).mpr (by omega))
  have hR1 : 1 ≤ Multiset.count Q (normalizedFactors I.radical) :=
    (iff_of_ideal_lem_24 h_step_17208 hR 1).mp (by rw [pow_one, Ideal.dvd_iff_le]; exact hQ.radical_le_iff.mpr h_step_38780)
  have h_step_2433 : Multiset.count Q (normalizedFactors I.radical) < 2 := by
    by_contra h
    exact of_ideal_lem_97 h_step_17208 hI ((iff_of_ideal_lem_24 h_step_17208 hR 2).mpr (by omega))
  omega


omit [CharZero k] in
theorem alg_hom_iff_lem_6 (y : K) :
    (∃ r ∈ ((maximalIdeal (aux_sym_5398 k t P)).map
        (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K))).radical, (r : K) = y) ↔
      ∀ O : ValuationSubring K, aux_decl_277 k K t P O → y ∈ O ∧ O.valuation y < 1 := by
  rw [alg_hom_lem_6]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩ O hO
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    have h_step_46878 : (r : K) ∈ O := (aux_iff_lem_745 k t P _).mpr r.2 O hO
    have h_step_29086 : (c : K) ∈ O := (aux_iff_lem_745 k t P _).mpr c.2 O hO
    refine ⟨h_step_46878, lt_of_not_ge fun aux_sym_1561 => ?_⟩
    have h1 : O.valuation r = 1 := le_antisymm ((O.valuation_le_one_iff _).mpr h_step_46878) aux_sym_1561
    have h2 := congrArg (fun x : integralClosure (aux_sym_5398 k t P) K => O.valuation (x : K)) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, aeval_eq_lem_104, map_mul, map_pow, h1,
      one_pow] at h2
    have h3 : O.valuation (c : K) * O.valuation (aeval t P) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr h_step_29086)) hO.2.2
    exact h3.ne h2
  · intro h
    have h_step_17361 : IsIntegral (aux_sym_5398 k t P) y := (aux_iff_lem_745 k t P y).mp fun O hO => (h O hO).1
    refine ⟨⟨y, h_step_17361⟩, ?_, rfl⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    by_contra h_step_49566
    let AuxStruct50 := (integralClosure (aux_sym_5398 k t P) K).toSubring
    let Q' : Ideal AuxStruct50 := Q
    have : Q'.IsPrime := hQ
    obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime AuxStruct50 Q')
    obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.mp hV
    have h_step_36524 : ∀ x ∈ integralClosure (aux_sym_5398 k t P) K, x ∈ V := fun x hx =>
      hsub (LocalSubring.le_ofPrime AuxStruct50 Q' (show x ∈ AuxStruct50 from hx))
    have hPQ : auxDef_7016 k t P ∈ Q := hIQ (Ideal.mem_span_singleton_self _)
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime AuxStruct50 Q').toSubring Q' (auxDef_7016 k t P : AuxStruct50)).mpr hPQ
    have h_step_38647 : V.valuation (aeval t P) < 1 := by
      rw [← aeval_eq_lem_104]
      refine (V.valuation_lt_one_iff ⟨_, h_step_36524 _ (auxDef_7016 k t P).2⟩).mp fun hu => ?_
      exact hmax (hloc.map_nonunit _ hu)
    have hO := of_aeval_lem_7 k t P V (fun a => h_step_36524 _ ((integralClosure _ K).algebraMap_mem a)) h_step_38647
    have hunit := IsLocalization.map_units (LocalSubring.ofPrime AuxStruct50 Q').toSubring
      (⟨(⟨y, h_step_17361⟩ : AuxStruct50), h_step_49566⟩ : Q'.primeCompl)
    have h_step_22935 : IsUnit (⟨y, h_step_36524 _ h_step_17361⟩ : V) := hunit.map (Subring.inclusion hsub)
    exact ((V.valuation_eq_one_iff _).mp h_step_22935).not_lt (h V hO).2


theorem alg_hom_iff_lem_56 (hT : idealAlgHomDef_8) (s : K) :
    s ∈ FractionalIdeal.dual (aux_sym_5398 k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (aux_sym_5398 k t P) K)⁰ K) ↔
      ∃ r ∈ ((maximalIdeal (aux_sym_5398 k t P)).map
        (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K))).radical,
          (r : K) = s * aeval t P := by
  set R := ((maximalIdeal (aux_sym_5398 k t P)).map
    (algebraMap (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K))).radical
  set D := differentIdeal (aux_sym_5398 k t P) (integralClosure (aux_sym_5398 k t P) K)
  have hP0 : aeval t P ≠ 0 := by rw [← aeval_eq_lem_104]; exact_mod_cast aux_ne_zero_lem_303 k t P
  have h_step_35907 : FractionalIdeal.dual (aux_sym_5398 k t P) k⟮t⟯
      (1 : FractionalIdeal (integralClosure (aux_sym_5398 k t P) K)⁰ K) = (D : FractionalIdeal _ K)⁻¹ := by
    rw [coeIdeal_differentIdeal (aux_sym_5398 k t P) k⟮t⟯ K, inv_inv]
  have hmul : (D : FractionalIdeal (integralClosure (aux_sym_5398 k t P) K)⁰ K) * (R : FractionalIdeal _ K) =
      FractionalIdeal.spanSingleton _ (aeval t P) := by
    rw [← FractionalIdeal.coeIdeal_mul, alg_hom_lem_48 k t P hT, alg_hom_lem_6,
      FractionalIdeal.coeIdeal_span_singleton, ← aeval_eq_lem_104]
    rfl
  have hinv : (D : FractionalIdeal (integralClosure (aux_sym_5398 k t P) K)⁰ K)⁻¹ =
      FractionalIdeal.spanSingleton _ (aeval t P)⁻¹ * (R : FractionalIdeal _ K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, hmul, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hP0,
      FractionalIdeal.spanSingleton_one]
  rw [h_step_35907, hinv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨r, hr, by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]; rfl⟩
  · rintro ⟨r, hr, hrs⟩
    refine ⟨r, (FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩, ?_⟩
    change s = (aeval t P)⁻¹ * (r : K)
    rw [hrs, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

end AuxNs2927

open Polynomial IntermediateField nonZeroDivisors AuxNs2927 in
theorem aux_lem_3517 : AuxNs2927 := by
  intro hT hU k K _ _ _ _ t P ht hfd hP s
  have : Fact (Transcendental k t) := ⟨ht⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ := polyAevalDef_13 k t
  have hL : (∀ x ∈ polyDef_201 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧
      (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      s ∈ FractionalIdeal.dual (aux_sym_5398 k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (aux_sym_5398 k t P) K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨c, hc⟩ := (poly_aeval_iff_lem_7 k t P _).mpr
        (h b ((aux_iff_lem_745 k t P _).mpr b.2))
      exact ⟨c, Subtype.ext hc⟩
    · intro h x hx
      obtain ⟨c, hc⟩ := h (algebraMap (integralClosure (aux_sym_5398 k t P) K) K
        ⟨x, (aux_iff_lem_745 k t P x).mp hx⟩) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
      exact (poly_aeval_iff_lem_7 k t P _).mp ⟨c, congrArg (fun e : k⟮t⟯ => (e : K)) hc⟩
  rw [hL, alg_hom_iff_lem_56 k t P hT s, alg_hom_iff_lem_6 k t P]
  refine forall₂_congr fun O hO => ⟨fun ⟨hy, hlt⟩ π hπ => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := (hπ.2.2 _ hy).mp hlt
    rwa [hyz, mul_div_cancel_left₀ _ hπ.2.1]
  · have hP0 : aeval t P ≠ 0 := fun h0 => hP.ne_zero ((transcendental_iff.mp ht) _ h0)
    have hout : (aeval t P)⁻¹ ∉ O := fun aux_sym_7472 => by
      have h1 := mul_le_of_le_one_left' (b := O.valuation (aeval t P)⁻¹)
        (a := O.valuation (aeval t P)) ((O.valuation_le_one_iff _).mpr aux_sym_7472)
      rw [← map_mul, inv_mul_cancel₀ hP0, map_one] at h1
      exact (lt_of_le_of_lt h1 hO.2.2).false
    obtain ⟨π, hπ⟩ := hU k K t ht hfd O hO.1 ⟨_, hout⟩
    have h1 := h π hπ
    have hy : s * aeval t P = π * (s * aeval t P / π) := (mul_div_cancel₀ _ hπ.2.1).symm
    have h_step_33697 : s * aeval t P ∈ O := hy ▸ mul_mem hπ.1 h1
    exact ⟨h_step_33697, (hπ.2.2 _ h_step_33697).mpr ⟨_, h1, hy⟩⟩

end aux_sym_5167.aux_sym_9420
