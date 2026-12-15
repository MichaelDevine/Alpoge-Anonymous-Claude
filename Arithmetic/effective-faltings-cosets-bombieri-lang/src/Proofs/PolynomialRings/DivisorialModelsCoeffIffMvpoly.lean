module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.CompleteVarieties

namespace PolynomialRingsNs920

theorem coeff_iff_of_mvpoly_poly_lem_6 {σ R : Type*} [CommRing R] (i : σ) (x : MvPolynomial σ R) :
    X i ∣ x ↔ ∀ m, ¬ Finsupp.single i 1 ≤ m → x.coeff m = 0 := by
  rw [X_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h m hm
    simpa [h] using (coeff_modMonomial_of_not_le x hm).symm
  · intro h
    ext m
    by_cases hm : Finsupp.single i 1 ≤ m
    · simp [coeff_modMonomial_of_le x hm]
    · simp [coeff_modMonomial_of_not_le x hm, h m hm]

theorem polynomial_rings_iff_of_mvpoly_poly_lem_22 {σ R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (i : σ) (x : MvPolynomial σ R) : X i ∣ map f x ↔ X i ∣ x := by
  simp only [coeff_iff_of_mvpoly_poly_lem_6, coeff_map]
  exact forall_congr' fun m ↦ imp_congr_right fun _ ↦ map_eq_zero_iff f hf

variable {K : Type} [Field K] [CharZero K]

theorem artin_galois_mem_lem_880 {n : ℕ} {O : ValuationSubring K} {z : Fin n → K} (hO : SchemesCurvesSchemeNs O z) : ∀ a ∈ ring z, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hO.2 j
  | algebraMap q =>
    rw [eq_ratCast (algebraMap ℚ K) q]
    exact hO.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem artin_galois_mem_lem_1300 (O : ValuationSubring K) (A : Subalgebra ℚ K) (hA : ∀ a ∈ A, a ∈ O) {x : K}
    (hx : IsIntegral A x) : x ∈ O := by
  let f : A →+* O :=
    { toFun := fun a ↦ ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
  letI : Algebra A O := f.toAlgebra
  haveI : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp (hx.tower_top (A := O))
  exact hy ▸ y.2

def convexMeasureDef_30 (O : ValuationSubring K) {R : Type*} [CommRing R] (f : R →+* K) (hf : ∀ r, f r ∈ O) : Ideal R :=
  (IsLocalRing.maximalIdeal O).comap (f.codRestrict O hf)

instance (O : ValuationSubring K) {R : Type*} [CommRing R] (f : R →+* K) (hf : ∀ r, f r ∈ O) :
    (convexMeasureDef_30 O f hf).IsPrime :=
  Ideal.comap_isPrime _ _

theorem val_iff_lem_316 (O : ValuationSubring K) {R : Type*} [CommRing R] (f : R →+* K) (hf : ∀ r, f r ∈ O) (r : R) :
    r ∈ convexMeasureDef_30 O f hf ↔ O.valuation (f r) < 1 :=
  (O.valuation_lt_one_iff _).trans Iff.rfl

theorem val_le_lem_100 (B : Subring K) (q : Ideal B) [q.IsPrime] :
    ∃ V : ValuationSubring K, (∀ b : B, (b : K) ∈ V) ∧ (∀ b : B, b ∉ q → V.valuation b = 1) ∧
      ∀ b : B, b ∈ q → V.valuation b < 1 := by
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime B q).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hV
  let S := (LocalSubring.ofPrime B q).toSubring
  haveI : IsLocalHom (Subring.inclusion hle) := hloc
  have zmodDef_48 : ∀ b : B, ((Subring.inclusion hle (algebraMap B S b) : V) : K) = b := fun _ ↦ rfl
  refine ⟨V, fun b ↦ hle (LocalSubring.le_ofPrime B q b.2), fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hu : IsUnit (algebraMap B S b) := (IsLocalization.AtPrime.isUnit_to_map_iff S q b).mpr hb
    rw [← zmodDef_48]
    exact (V.valuation_eq_one_iff _).mp (hu.map (Subring.inclusion hle))
  · have hm : algebraMap B S b ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S q b).mpr hb
    let g : V →+* V.toLocalSubring.toSubring :=
      { toFun := fun x ↦ ⟨x, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
        map_add' := fun _ _ ↦ rfl }
    refine (V.valuation_lt_one_iff ⟨(b : K), hle (LocalSubring.le_ofPrime B q b.2)⟩).mp fun hu ↦ ?_
    exact hm (isUnit_of_map_unit (Subring.inclusion hle) _ (hu.map g))

end PolynomialRingsNs920

open PolynomialRingsNs920 in
theorem core_arithmetic_eq_lem_18366 : PolynomialRingsNs920 := by
  intro K _ _ O n z i hz hO hzi
  have h_step_hyp_18290 := artin_galois_mem_lem_880 hO
  let e := hz.aevalEquiv
  have he : ∀ c : MvPolynomial (Fin n) ℚ, ((e c : ring z) : K) = aeval z c := hz.algebraMap_aevalEquiv
  haveI : IsIntegrallyClosed (ring z) := IsIntegrallyClosed.of_equiv e.toRingEquiv
  let B := integralClosure (ring z) K
  haveI : Algebra.IsIntegral (ring z) B := ⟨fun x ↦ integralClosure.isIntegral x⟩
  haveI : FaithfulSMul (ring z) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b h ↦
    Subtype.ext (congrArg (fun x : B ↦ (x : K)) h)
  have h_eq_hyp_8564 : ∀ b : B, (b : K) ∈ O := fun b ↦ artin_galois_mem_lem_1300 O (ring z) h_step_hyp_18290 b.2
  let Q : Ideal B := convexMeasureDef_30 O (B.val : B →+* K) h_eq_hyp_8564
  let P : Ideal (ring z) := Q.under (ring z)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  haveI : Q.LiesOver P := ⟨rfl⟩
  have hpr : Prime (e (X i)) := (MulEquiv.prime_iff e).mpr X_prime
  let p : Ideal (ring z) := Ideal.span {e (X i)}
  haveI : p.IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have h_eq_hyp_6500 : ((e (X i) : ring z) : K) = z i := by rw [he, aeval_X]
  have hpP : p ≤ P := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine (val_iff_lem_316 O (B.val : B →+* K) h_eq_hyp_8564 _).mpr ?_
    show O.valuation ((e (X i) : ring z) : K) < 1
    rw [h_eq_hyp_6500]
    exact hzi
  obtain ⟨q, h_step_hyp_4534, hq, hqp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) Q hpP
  have hpq : ∀ a : ring z, a ∈ p ↔ algebraMap (ring z) B a ∈ q := fun a ↦ by
    rw [hqp.over]
    exact Iff.rfl
  let q' : Ideal B.toSubring := q
  haveI : q'.IsPrime := hq
  obtain ⟨V, h_prod_eq_hyp_14, hunit, hmax⟩ := val_le_lem_100 B.toSubring q'
  have h_step_hyp_1986 : ∀ a : ring z, (a : K) ∈ V := fun a ↦ h_prod_eq_hyp_14 (algebraMap (ring z) B a)
  have hmem : ∀ c : MvPolynomial (Fin n) ℤ, (e (map (algebraMap ℤ ℚ) c) ∈ p ↔ X i ∣ c) := fun c ↦ by
    rw [Ideal.mem_span_singleton, map_dvd_iff e, polynomial_rings_iff_of_mvpoly_poly_lem_22 (algebraMap ℤ ℚ).injective_int]
  have zmodDef_48 : ∀ c : MvPolynomial (Fin n) ℤ, ((e (map (algebraMap ℤ ℚ) c) : ring z) : K) = aeval z c := fun c ↦ by
    rw [he, aeval_map_algebraMap]
  refine ⟨V, fun _ ↦ ⟨⟨fun r ↦ ?_, fun j ↦ ?_⟩, ?_, fun c _ hc ↦ ?_⟩, fun b hb hb1 ↦ ?_⟩
  · rw [← eq_ratCast (algebraMap ℚ K) r]
    exact h_step_hyp_1986 ⟨_, (ring z).algebraMap_mem r⟩
  · exact h_step_hyp_1986 ⟨z j, Algebra.subset_adjoin (Set.mem_range_self j)⟩
  · rw [← h_eq_hyp_6500]
    exact hmax (algebraMap (ring z) B (e (X i))) ((hpq _).mp (Ideal.mem_span_singleton_self _))
  · rw [← zmodDef_48]
    exact hunit (algebraMap (ring z) B _) fun hq' ↦ hc ((hmem c).mp ((hpq _).mpr hq'))
  · refine hunit ⟨b, hb⟩ fun hbq ↦ ?_
    exact (ne_of_lt ((val_iff_lem_316 O (B.val : B →+* K) h_eq_hyp_8564 _).mp (h_step_hyp_4534 hbq))) hb1

end Arithmetic2.DivisorialModels
