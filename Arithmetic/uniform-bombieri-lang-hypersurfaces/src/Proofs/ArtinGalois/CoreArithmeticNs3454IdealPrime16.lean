module
public import Proofs.MatrixLinear.CoreArithmeticNs3454CoreArithmeticNs3598
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Module

@[expose] public section
noncomputable section

namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField

namespace ArtinGaloisNs1352

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev idealPrimeDef_16 (k : Type) [Field k] : Ideal k[X] := Ideal.span {X}

instance h_step_hyp_20672 : (idealPrimeDef_16 k).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

abbrev primeDef_164 (k : Type) [Field k] := Localization.AtPrime (idealPrimeDef_16 k)

instance h_step_hyp_19236 : IsDiscreteValuationRing (primeDef_164 k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := idealPrimeDef_16 k) (by simp [idealPrimeDef_16]) _

theorem ideal_coeff_iff_lem {q : k[X]} : q ∈ (idealPrimeDef_16 k).primeCompl ↔ q.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, idealPrimeDef_16, Ideal.mem_span_singleton, X_dvd_iff]

theorem coeff_nat_deg_ne_zero_lem_2 {q : k[X]} (hq : q ∈ (idealPrimeDef_16 k).primeCompl) : q ≠ 0 := by
  rintro rfl
  exact ideal_coeff_iff_lem.mp hq (coeff_zero _)

theorem artin_galois_eq_of_nat_deg_lem_8 {x : K} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) * x ^ N = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using eval₂_reflect_mul_pow (algebraMap k K) x N p hp

theorem coeff_eq_lem_906 (N : ℕ) (p : k[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]

theorem coeff_nat_deg_le_lem_108 (N : ℕ) (p : k[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

theorem nat_deg_le_lem_70 {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

theorem matrix_linear_ne_zero_lem_824 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

theorem submodule_ne_zero_lem_2 {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  rintro ⟨q, polynomial_rings_eq_lem_1442, hq⟩
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  apply ht
  refine ⟨reflect q.natDegree q, by rwa [Ne, reflect_eq_zero_iff], ?_⟩
  have h := artin_galois_eq_of_nat_deg_lem_8 (inv_ne_zero matrix_linear_exists_lem_1318) (le_refl q.natDegree)
  rw [inv_inv, hq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero matrix_linear_exists_lem_1318))

def artinGaloisDef_832 (t : K) : k⟮t⟯ := (AdjoinSimple.gen k t)⁻¹

theorem artin_galois_eq_lem_4332 (t : K) : (artinGaloisDef_832 (k := k) t : K) = t⁻¹ := by
  simp [artinGaloisDef_832]

theorem artin_galois_eq_lem_6564 (t : K) (p : k[X]) : ((aeval (artinGaloisDef_832 (k := k) t) p : k⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← artin_galois_eq_lem_4332 (k := k) t]
  exact (aeval_algebraMap_apply K (artinGaloisDef_832 (k := k) t) p).symm

theorem artin_galois_prop_lem_466 {t : K} (ht : Transcendental k t) (q : (idealPrimeDef_16 k).primeCompl) :
    IsUnit (aeval (artinGaloisDef_832 (k := k) t) (q : k[X])) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h' := congrArg (fun z : k⟮t⟯ => (z : K)) h
  simp only [artin_galois_eq_lem_6564, ZeroMemClass.coe_zero] at h'
  exact submodule_ne_zero_lem_2 ht ⟨q, coeff_nat_deg_ne_zero_lem_2 q.2, h'⟩

def mvpolyPolyDef_4 {t : K} (ht : Transcendental k t) : primeDef_164 k →+* k⟮t⟯ :=
  IsLocalization.lift (M := (idealPrimeDef_16 k).primeCompl) (g := (aeval (artinGaloisDef_832 (k := k) t)).toRingHom)
    (artin_galois_prop_lem_466 ht)

def matrixLinearDef_18 {t : K} (ht : Transcendental k t) : primeDef_164 k →+* K :=
  (algebraMap k⟮t⟯ K).comp (mvpolyPolyDef_4 ht)

@[instance_reducible]
def artinGaloisDef_334 {t : K} (ht : Transcendental k t) : Algebra (primeDef_164 k) k⟮t⟯ :=
  (mvpolyPolyDef_4 ht).toAlgebra

theorem artin_galois_eq_lem_3424 {t : K} (ht : Transcendental k t) (p : k[X]) (q : (idealPrimeDef_16 k).primeCompl) :
    (mvpolyPolyDef_4 ht (IsLocalization.mk' (primeDef_164 k) p q) : K) = aeval t⁻¹ p / aeval t⁻¹ (q : k[X]) := by
  have hq := artin_galois_prop_lem_466 ht q
  have h : mvpolyPolyDef_4 ht (IsLocalization.mk' _ p q) = aeval (artinGaloisDef_832 (k := k) t) p / aeval (artinGaloisDef_832 (k := k) t) (q : k[X]) := by
    rw [mvpolyPolyDef_4, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hq.ne_zero]
  rw [h, IntermediateField.coe_div, artin_galois_eq_lem_6564, artin_galois_eq_lem_6564]

theorem artin_galois_eq_lem_1170 {t : K} (ht : Transcendental k t) (p : k[X]) :
    (mvpolyPolyDef_4 ht (algebraMap k[X] (primeDef_164 k) p) : K) = aeval t⁻¹ p := by
  rw [mvpolyPolyDef_4, IsLocalization.lift_eq]
  exact artin_galois_eq_lem_6564 t p

theorem artin_galois_eq_lem_494 {t : K} (ht : Transcendental k t) (c : k) :
    (mvpolyPolyDef_4 ht (algebraMap k[X] (primeDef_164 k) (C c)) : K) = algebraMap k K c := by
  rw [artin_galois_eq_lem_1170, aeval_C]

theorem mvpoly_poly_exists_lem_32 {t : K} (ht : Transcendental k t) (r : primeDef_164 k) :
    ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ (mvpolyPolyDef_4 ht r : K) = aeval t a / aeval t b := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (idealPrimeDef_16 k).primeCompl r
  have matrix_linear_exists_lem_1318 := inv_ne_zero (matrix_linear_ne_zero_lem_824 ht)
  set N := max p.natDegree (q : k[X]).natDegree
  have polynomial_rings_eq_lem_1442 : (reflect N (q : k[X])).coeff N ≠ 0 := by
    rw [coeff_nat_deg_le_lem_108]
    exact ideal_coeff_iff_lem.mp q.2
  refine ⟨reflect N p, reflect N q, fun h => polynomial_rings_eq_lem_1442 (by rw [h, coeff_zero]),
    (nat_deg_le_lem_70 (le_max_left _ _)).trans (le_natDegree_of_ne_zero polynomial_rings_eq_lem_1442), ?_⟩
  rw [artin_galois_eq_lem_3424, ← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 (le_max_left _ _ : p.natDegree ≤ N),
    ← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 (le_max_right _ _ : (q : k[X]).natDegree ≤ N), inv_inv,
    mul_div_mul_right _ _ (pow_ne_zero _ matrix_linear_exists_lem_1318)]

theorem artin_galois_eq_of_nat_deg_lem {t : K} (ht : Transcendental k t) {a b : k[X]} (hb : b ≠ 0)
    (hab : a.natDegree ≤ b.natDegree) :
    ∃ r : primeDef_164 k, (mvpolyPolyDef_4 ht r : K) = aeval t a / aeval t b := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have hq : reflect b.natDegree b ∈ (idealPrimeDef_16 k).primeCompl := by
    rw [ideal_coeff_iff_lem, coeff_eq_lem_906]
    exact leadingCoeff_ne_zero.mpr hb
  refine ⟨IsLocalization.mk' _ (reflect b.natDegree a) ⟨_, hq⟩, ?_⟩
  rw [artin_galois_eq_lem_3424, ← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 hab, ← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 le_rfl]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ matrix_linear_exists_lem_1318)).symm

theorem inj_eq_lem_280 {t : K} (ht : Transcendental k t) : Function.Injective (mvpolyPolyDef_4 ht) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (idealPrimeDef_16 k).primeCompl r
  have h := congrArg (fun z : k⟮t⟯ => (z : K)) hr
  simp only [artin_galois_eq_lem_3424, ZeroMemClass.coe_zero, div_eq_zero_iff] at h
  have hp : p = 0 := by
    by_contra hp
    rcases h with h | h
    · exact submodule_ne_zero_lem_2 ht ⟨p, hp, h⟩
    · exact submodule_ne_zero_lem_2 ht ⟨q, coeff_nat_deg_ne_zero_lem_2 q.2, h⟩
  rw [hp, IsLocalization.mk'_zero]

theorem artin_galois_mem_lem_4 {t : K} (ht : Transcendental k t) :
    letI := artinGaloisDef_334 ht; IsFractionRing (primeDef_164 k) k⟮t⟯ := by
  let _ := artinGaloisDef_334 ht
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have : FaithfulSMul (primeDef_164 k) k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (inj_eq_lem_280 ht)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff k (z : K)).mp z.2
  set N := max p.natDegree q.natDegree
  have hX : (X ^ N : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  obtain ⟨x, hx⟩ := artin_galois_eq_of_nat_deg_lem ht (a := p) hX (by rw [natDegree_X_pow]; exact le_max_left _ _)
  obtain ⟨y, hy⟩ := artin_galois_eq_of_nat_deg_lem ht (a := q) hX (by rw [natDegree_X_pow]; exact le_max_right _ _)
  refine ⟨x, y, Subtype.ext ?_⟩
  change (z : K) = (mvpolyPolyDef_4 ht x : K) / (mvpolyPolyDef_4 ht y : K) at *
  rw [hz, hx, hy, map_pow, aeval_X, div_div_div_cancel_right₀ (pow_ne_zero _ matrix_linear_exists_lem_1318)]

theorem artin_galois_prop_lem_2 (hK : ArtinGaloisStruct84 k K) {t : K} (ht : Transcendental k t) :
    Algebra.IsAlgebraic k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have h := hb.isAlgebraic_field
  rwa [Set.range_const] at h

theorem artin_galois_finite_lem_48 (hK : ArtinGaloisStruct84 k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have := artin_galois_prop_lem_2 hK ht
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {V : ValuationSubring K} (hk : IsArtinGaloisMemPred28 k K V) {y : K} (hy : y ∈ V) (p : k[X]) :
    aeval y p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hy _)

theorem val_eq_lem_216 {V : ValuationSubring K} (hk : IsArtinGaloisMemPred28 k K V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (hk c)
  have h2 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
  have coeff_ne_zero_of_val_lem : V.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)).mp h2)

theorem artin_galois_mem_lem_654 {t : K} (ht : Transcendental k t) {V : ValuationSubring K} (hk : IsArtinGaloisMemPred28 k K V)
    (htV : t ∉ V) (r : primeDef_164 k) : (mvpolyPolyDef_4 ht r : K) ∈ V := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (idealPrimeDef_16 k).primeCompl r
  have hu : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left htV
  have hvu : V.valuation t⁻¹ < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr hu) fun h => htV ?_
    rw [← V.valuation_le_one_iff, ← inv_inv t, map_inv₀, h, inv_one]
  have hc := val_eq_lem_216 hk (ideal_coeff_iff_lem.mp q.2)
  have hq : V.valuation (aeval t⁻¹ (q : k[X])) = 1 := by
    rw [← divX_mul_X_add (q : k[X]), map_add, map_mul, aeval_X, aeval_C, add_comm,
      Valuation.map_add_eq_of_lt_left _ ?_, hc]
    rw [hc, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 hk hu _))).trans_lt hvu
  rw [artin_galois_eq_lem_3424, div_eq_mul_inv]
  refine mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hk hu p) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hq, inv_one]

theorem artin_galois_iff_lem_418 (s : Set K) (x : K) :
    (∀ V : ValuationSubring K, s ⊆ V → x ∈ V) ↔ IsIntegral (Subring.closure s) x := by
  have h := congrArg (x ∈ ·) (iInf_valuationSubring_superset (s := s))
  simp only [eq_iff_iff, Subring.mem_iInf, Subtype.forall, Subalgebra.mem_toSubring,
    mem_integralClosure_iff] at h
  exact h

theorem artin_galois_iff_of_inj_lem_4 {R : Type} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    IsIntegral (Subring.closure (Set.range (algebraMap R K))) x ↔ IsIntegral R x := by
  rw [← RingHom.coe_range, Subring.closure_eq]
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K)
      (RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)) h
  · intro h
    exact IsIntegral.map_of_comp_eq (algebraMap R K).rangeRestrict (RingHom.id K) rfl h

theorem artin_galois_mem_lem_682 (hK : ArtinGaloisStruct84 k K) {t : K} (ht : Transcendental k t)
    {V : ValuationSubring K} (hV : (k⟮t⟯ : Set K) ⊆ V) (y : K) : y ∈ V := by
  have := artin_galois_prop_lem_2 hK ht
  have hy : IsIntegral k⟮t⟯ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  refine (artin_galois_iff_lem_418 _ y).mpr ?_ V hV
  exact IsIntegral.map_of_comp_eq
    ((algebraMap k⟮t⟯ K).codRestrict _ fun z => Subring.subset_closure z.2) (RingHom.id K) rfl hy

theorem artin_galois_subset_lem_2 {t : K} (ht : Transcendental k t) {V : ValuationSubring K}
    (hV : ∀ r, (mvpolyPolyDef_4 ht r : K) ∈ V) (htV : t ∈ V) : (k⟮t⟯ : Set K) ⊆ V := by
  intro z hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  have hk : IsArtinGaloisMemPred28 k K V := fun c => by
    simpa only [artin_galois_eq_lem_494] using hV (algebraMap k[X] _ (C c))
  rw [div_eq_mul_inv]
  refine mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hk htV p) ?_
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨r, hr⟩ := artin_galois_eq_of_nat_deg_lem ht (a := 1) hq (by simp)
    rw [map_one, one_div] at hr
    exact hr ▸ hV r

theorem artin_galois_mem_lem_170 (hK : ArtinGaloisStruct84 k K) {t : K} (ht : Transcendental k t) (x : K) :
    x ∈ IsAbsMemPred42 k K t ↔ ∀ V : ValuationSubring K, Set.range (matrixLinearDef_18 ht) ⊆ V → x ∈ V := by
  simp only [IsAbsMemPred42, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    have hV' : ∀ r, (mvpolyPolyDef_4 ht r : K) ∈ V := fun r => hV ⟨r, rfl⟩
    by_cases htV : t ∈ V
    · exact artin_galois_mem_lem_682 hK ht (artin_galois_subset_lem_2 ht hV' htV) x
    · exact hx V (fun c => by simpa only [artin_galois_eq_lem_494] using hV' (algebraMap k[X] _ (C c))) htV
  · intro hx O hk h_mem_hyp_2992
    exact hx O (Set.range_subset_iff.mpr (artin_galois_mem_lem_654 ht hk h_mem_hyp_2992))

end ArtinGaloisNs1352

open ArtinGaloisNs1352 in
theorem artin_galois_eq_lem_3046 : ArtinGaloisNs1352 := by
  intro k K _ _ _ _ hK t ht
  let _ := artinGaloisDef_334 ht
  let _ : Algebra (primeDef_164 k) K := (matrixLinearDef_18 ht).toAlgebra
  have : IsScalarTower (primeDef_164 k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := artin_galois_mem_lem_4 ht
  have := artin_galois_finite_lem_48 hK ht
  have := artin_galois_prop_lem_2 hK ht
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.IsTorsionFree (primeDef_164 k) K := .trans_faithfulSMul (primeDef_164 k) k⟮t⟯ K
  have : Module.Free (primeDef_164 k) (integralClosure (primeDef_164 k) K) :=
    IsIntegralClosure.module_free (primeDef_164 k) k⟮t⟯ K _
  have : Module.Finite (primeDef_164 k) (integralClosure (primeDef_164 k) K) :=
    IsIntegralClosure.finite (primeDef_164 k) k⟮t⟯ K _
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure (primeDef_164 k) K)
      (nonZeroDivisors (primeDef_164 k))) K :=
    IsIntegralClosure.isLocalization (primeDef_164 k) k⟮t⟯ K _
  let b := (Module.Free.chooseBasis (primeDef_164 k) (integralClosure (primeDef_164 k) K)).reindex
    (Fintype.equivFin _)
  let wittSumDef_2 := b.localizationLocalization k⟮t⟯ (nonZeroDivisors (primeDef_164 k)) K
  have h_step_hyp_50392 : ⇑wittSumDef_2 = fun l => (b l : K) := funext fun l => b.localizationLocalization_apply _ _ _ l
  have hinj : Function.Injective (algebraMap (primeDef_164 k) K) :=
    (algebraMap k⟮t⟯ K).injective.comp (inj_eq_lem_280 ht)
  refine ⟨_, fun l => (b l : K), h_step_hyp_50392 ▸ wittSumDef_2.linearIndependent, h_step_hyp_50392 ▸ wittSumDef_2.span_eq, fun x => ?_⟩
  have hmem : x ∈ IsAbsMemPred42 k K t ↔ x ∈ integralClosure (primeDef_164 k) K := by
    rw [artin_galois_mem_lem_170 hK ht, artin_galois_iff_lem_418, mem_integralClosure_iff]
    exact artin_galois_iff_of_inj_lem_4 hinj x
  rw [hmem]
  constructor
  · intro hx
    choose a c hc0 IsPolyCoeffNatDegLePred6 heq using fun l => mvpoly_poly_exists_lem_32 ht (b.repr ⟨x, hx⟩ l)
    refine ⟨a, c, hc0, IsPolyCoeffNatDegLePred6, ?_⟩
    refine (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← heq l]
    rfl
  · rintro ⟨a, c, hc0, IsPolyCoeffNatDegLePred6, rfl⟩
    refine sum_mem fun l _ => ?_
    obtain ⟨r, hr⟩ := artin_galois_eq_of_nat_deg_lem ht (hc0 l) (IsPolyCoeffNatDegLePred6 l)
    rw [← hr]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (b l).2

end Arithmetic2.CoreArithmeticNs3454
