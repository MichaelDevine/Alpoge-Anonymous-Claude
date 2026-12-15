import Mathlib.RepresentationTheory.Basic
import Proofs.ArtinGalois.PolynomialRingsNs24ArtinGaloisEq
import Proofs.ArtinGalois.PolynomialRingsNs24CoreArithmetic3952

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604} [NumberField K]

theorem artin_galois_eq_lem_1730 (w : Place K) : Nonempty (SchemesCurvesPointsNs4 w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, h_eq_hyp_6708, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  let e : artinGaloisDef_782 →+* PadicAlgCl p :=
    (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 artinGaloisDef_782) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 artinGaloisDef_782))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 artinGaloisDef_782), R.IsPrime → (p : 𝓞 artinGaloisDef_782) ∈ R → ∀ n : ℤ,
      (n : 𝓞 artinGaloisDef_782) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 core_arithmetic_eq_lem_23628 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using core_arithmetic_eq_lem_23628))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 artinGaloisDef_782) ∈ Place.idealDef_172 e := by
    change ‖e ((p : 𝓞 artinGaloisDef_782) : artinGaloisDef_782)‖ < 1
    rw [show ((p : 𝓞 artinGaloisDef_782) : artinGaloisDef_782) = p from map_natCast
      (algebraMap (𝓞 artinGaloisDef_782) artinGaloisDef_782) p, map_natCast,
      AbelianHeightsNs2.norm_iff_lem_4]
  have log_sum_prod_exists_lem : (p : 𝓞 artinGaloisDef_782) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at h_eq_hyp_6708
  obtain ⟨g, hg⟩ := artin_galois_iff_of_ideal_prime_lem_4 ℚ (Place.idealDef_172 e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime log_sum_prod_exists_lem])
  exact ⟨⟨p, e.comp (g : artinGaloisDef_782 →+* artinGaloisDef_782), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem SchemesCurvesPointsNs4.artin_galois_iff_lem_444 {w : Place K} (E : SchemesCurvesPointsNs4 w) (n : ℤ) :
    IsSubmodulePrimeLePred2 w n ↔ (E.p : ℤ) ∣ n := by
  rw [IsSubmodulePrimeLePred2, E.above, show (((n : 𝓞 K) : K) : artinGaloisDef_782) = n from map_intCast
    (algebraMap (𝓞 K) artinGaloisDef_782) n,
    map_intCast, Place.norm_le_lem_1110, Padic.norm_intCast_lt_one_iff]

theorem finrank_prod_iff_lem {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (Place K), (∀ w, w ∈ S ↔ IsSubmodulePrimeLePred2 w n) ∧
    ∏ w ∈ S, idealCardDef w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : Place K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, IsSubmodulePrimeLePred2, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604} [NumberField K]

theorem norm_abs_exists_lem_8 {c : artinGaloisDef_782} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : Place K | ∃ E : SchemesCurvesPointsNs4 w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 artinGaloisDef_782, (x : artinGaloisDef_782) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := finrank_prod_iff_lem (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.artin_galois_iff_lem_444, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← Place.norm_le_lem_1110,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 artinGaloisDef_782) artinGaloisDef_782),
      ← eq_intCast (algebraMap ℤ (𝓞 artinGaloisDef_782)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (Place.prime_spectrum_norm_le_lem_2 E.e d)

theorem abs_exists_lem_202 (z : artinGaloisDef_782) :
    {w : Place K | ∃ g, IsValPrimeSpectrumLtPred w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ artinGaloisDef_782).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : artinGaloisDef_782 | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite artinGaloisDef_782).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    norm_abs_exists_lem_8 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (Place.norm_le_of_prime_lem_104 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem abs_exists_lem_24 {N : Subgroup (primeDef_158 K)} (ho : IsPrimeExistsPred238 N) :
    {w : Place K | ∃ g, IsValPrimeSpectrumLtPred w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => abs_exists_lem_202 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (primeDef_158 K) M} {ρ' : Representation R (primeDef_158 K) M'}
  {e : M →+ M' →+ Additive artinGaloisDef_782ˣ} {i : Γ →* primeDef_158 K}
variable [NumberField K] [Finite M] {w : Place K} {E : SchemesCurvesPointsNs4 w}

theorem abs_exists_lem_190 {N : Subgroup (primeDef_158 K)} (ho : IsPrimeExistsPred238 N) :
    {w : Place K | ∃ g, IsValPrimeSpectrumLtPred w g ∧ g ∉ N}.Finite :=
  abs_exists_lem_24 ho

end

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604}
variable [NumberField K] {w : Place K}

theorem artin_galois_eq_lem_9140 (E : SchemesCurvesPointsNs4 w) {N q : ℕ} (hw : ¬ IsSubmodulePrimeLePred2 w N)
    {g : RingAut artinGaloisDef_782} (hg : IsPrimePropPred8 E.e q g)
    {z : artinGaloisDef_782} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.artin_galois_iff_lem_444, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (Place.norm_eq_lem_262 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (Place.norm_le_lem_50 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604} [NumberField K] {w : Place K}

theorem artin_galois_eq_lem_566 (E : SchemesCurvesPointsNs4 w) {N : ℕ} (hw : ¬ IsSubmodulePrimeLePred2 w N)
    {g : primeDef_158 K} (hg : E.IsSchemesCurvesEqPred386 g) {z : artinGaloisDef_782}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using artin_galois_eq_lem_9140 E hw hg hz

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField IsDedekindDomain WithZero
variable {K : artinGaloisDef_1604} [NumberField K] {w : Place K}

theorem artin_galois_eq_lem_6996 (E : SchemesCurvesPointsNs4 w) :
    Place.primeSpectrumIdealDef_10 (E.e.comp (algebraMap K artinGaloisDef_782)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem val_norm_iff_lem_16 (E : SchemesCurvesPointsNs4 w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := Place.val_norm_iff_lem_10 (E.e.comp (algebraMap K artinGaloisDef_782)) (z := a)
  rwa [artin_galois_eq_lem_6996] at this

end ExplicitBounds.AbelianVariety

end
