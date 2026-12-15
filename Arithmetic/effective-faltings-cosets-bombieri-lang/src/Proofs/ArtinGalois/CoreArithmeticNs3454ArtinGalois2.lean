module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs3454CoreArithmeticIff
public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
namespace ArtinGaloisNs1610

open Polynomial IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_lem_2 (matrix_linear_mem_lem_1702 : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [matrix_linear_mem_lem_1702]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg

theorem ArtinGaloisStruct102 (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯

theorem artin_galois_finite_lem {t π : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K)
    (hπ : Transcendental k π) : FiniteDimensional k⟮π⟯ K := by
  have := artin_galois_prop_lem_2 (ArtinGaloisNs2790.artin_galois_eq_lem_7626 t ht hfin) hπ
  have := ArtinGaloisStruct102 (k := k) t
  have : Algebra.EssFiniteType k K := .comp k k⟮t⟯ K
  have : Algebra.EssFiniteType k⟮π⟯ K := .of_comp k k⟮π⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable (k) in
abbrev IsPolynomialRingsLePred (O : ValuationSubring K) (π : K) : ValuationSubring k⟮π⟯ := O.comap (algebraMap k⟮π⟯ K)

variable (k) in
def artinGaloisDef_756 (O : ValuationSubring K) (π : K) : IsPolynomialRingsLePred k O π →+* O where
  toFun r := ⟨algebraMap k⟮π⟯ K r, ValuationSubring.mem_comap.1 r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

instance (O : ValuationSubring K) (π : K) : Algebra (IsPolynomialRingsLePred k O π) O := (artinGaloisDef_756 k O π).toAlgebra

variable {O : ValuationSubring K} {π : K}

instance : IsLocalHom (algebraMap (IsPolynomialRingsLePred k O π) O) := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_left_inv
  have hK : (w : K) * algebraMap k⟮π⟯ K r = 1 := congrArg Subtype.val hw
  have hr0 : (r : k⟮π⟯) ≠ 0 := by
    rintro h
    rw [h, map_zero, mul_zero] at hK
    exact zero_ne_one hK
  have hinv : (r : k⟮π⟯)⁻¹ ∈ IsPolynomialRingsLePred k O π := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_left hK]
    exact w.2
  exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hr0))

theorem val_lt_of_ideal_prime_lem_2 (hπ : IsValIffPred K O π) : O.valuation π < 1 :=
  (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩

theorem ideal_eq_lem_6 (hπ : IsValIffPred K O π) :
    (maximalIdeal (IsPolynomialRingsLePred k O π)).map (algebraMap (IsPolynomialRingsLePred k O π) O) = maximalIdeal O := by
  let h_step_hyp_9886 : IsPolynomialRingsLePred k O π := ⟨⟨π, mem_adjoin_simple_self k π⟩, ValuationSubring.mem_comap.2 hπ.1⟩
  have h_mem_hyp_4190 : h_step_hyp_9886 ∈ maximalIdeal (IsPolynomialRingsLePred k O π) := by
    intro hu
    have hm : algebraMap (IsPolynomialRingsLePred k O π) O h_step_hyp_9886 ∈ maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O _).2 (val_lt_of_ideal_prime_lem_2 hπ)
    exact hm (hu.map _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ x hx) fun x hx => ?_
  rw [ValuationSubring.valuation_lt_one_iff] at hx
  obtain ⟨y, hy, hxy⟩ := (hπ.2.2 x x.2).1 hx
  have : x = algebraMap (IsPolynomialRingsLePred k O π) O h_step_hyp_9886 * ⟨y, hy⟩ := Subtype.ext hxy
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h_mem_hyp_4190)

theorem artin_galois_prop_lem_1452 [CharZero k] (hO : IsArtinGaloisMemPred28 k K O) :
    CharZero (ResidueField (IsPolynomialRingsLePred k O π)) := by
  let f : k →+* IsPolynomialRingsLePred k O π := (algebraMap k k⟮π⟯).codRestrict (IsPolynomialRingsLePred k O π) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  exact charZero_of_injective_ringHom ((residue _).comp f).injective

theorem zmod_prop_of_prime_lem_12 (halg : Algebra.IsAlgebraic k⟮π⟯ K) (u : O) :
    IsAlgebraic (ResidueField (IsPolynomialRingsLePred k O π)) (residue O u) := by
  obtain ⟨p, hp0, hpu⟩ := halg.isAlgebraic (u : K)
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => O.valuation (algebraMap k⟮π⟯ K (p.coeff j))) (nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := mem_support_iff.1 hi
  set q := p * C (p.coeff i)⁻¹ with hq
  have hqc : ∀ n, q.coeff n ∈ IsPolynomialRingsLePred k O π := by
    intro n
    rw [ValuationSubring.mem_comap, hq, coeff_mul_C]
    apply ValuationSubring.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hn : n ∈ p.support
    · exact mul_inv_le_one_of_le₀ (hmax n hn) zero_le
    · rw [notMem_support_iff.1 hn]
      simp
  obtain ⟨q', hq'⟩ := (mem_lifts (f := (IsPolynomialRingsLePred k O π).subtype) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hqc n⟩, rfl⟩)
  have h_ideal_mem_hyp_54 : q'.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (coeff · i) hq'
    simpa [coeff_map, hq, coeff_mul_C, hc] using h
  refine ⟨q'.map (residue _), fun h => ?_, ?_⟩
  · have h' := congrArg (coeff · i) h
    simp [coeff_map, h_ideal_mem_hyp_54] at h'
  · have h1 : (algebraMap (ResidueField (IsPolynomialRingsLePred k O π)) (ResidueField O)).comp (residue _) =
        (residue O).comp (algebraMap (IsPolynomialRingsLePred k O π) O) := RingHom.ext fun x => by simp
    have h2 : O.subtype.comp (algebraMap (IsPolynomialRingsLePred k O π) O) =
        (algebraMap k⟮π⟯ K).comp (IsPolynomialRingsLePred k O π).subtype := RingHom.ext fun _ => rfl
    have h3 : q'.eval₂ (algebraMap (IsPolynomialRingsLePred k O π) O) u = 0 := by
      apply Subtype.ext
      have h := Polynomial.hom_eval₂ q' (algebraMap (IsPolynomialRingsLePred k O π) O) O.subtype u
      rw [h2, ← eval₂_map, hq'] at h
      rw [ZeroMemClass.coe_zero]
      refine h.trans ?_
      rw [← aeval_def]
      change aeval (u : K) q = 0
      rw [hq, aeval_mul, hpu, zero_mul]
    rw [aeval_def, eval₂_map, h1, ← Polynomial.hom_eval₂, h3, map_zero]

theorem polynomial_rings_prop_of_deriv_coeff_lem [CharZero k] (hO : IsArtinGaloisMemPred28 k K O) (halg : Algebra.IsAlgebraic k⟮π⟯ K) :
    Algebra.IsSeparable (ResidueField (IsPolynomialRingsLePred k O π)) (ResidueField O) := by
  have := artin_galois_prop_lem_1452 (π := π) hO
  have : Algebra.IsAlgebraic (ResidueField (IsPolynomialRingsLePred k O π)) (ResidueField O) :=
    ⟨fun x => by
      obtain ⟨u, rfl⟩ := residue_surjective x
      exact zmod_prop_of_prime_lem_12 halg u⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

variable (k) in
abbrev abelianHeightsDef_8 (O : ValuationSubring K) (π : K) : Submodule O Ω[K⁄k] :=
  Submodule.span O {KaehlerDifferential.D k K π}

theorem artin_galois_mem_lem_292 {a : K} (ha : a ∈ O) {w : Ω[K⁄k]} (hw : w ∈ abelianHeightsDef_8 k O π) :
    a • w ∈ abelianHeightsDef_8 k O π := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : O) hw
  rwa [← algebraMap_smul K] at h

theorem artin_galois_iff_lem_708 {w : Ω[K⁄k]} :
    w ∈ abelianHeightsDef_8 k O π ↔ ∃ a ∈ O, w = a • KaehlerDifferential.D k K π := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, (algebraMap_smul K a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (algebraMap_smul K (⟨a, ha⟩ : O) _).symm⟩

theorem artin_galois_mem_lem_494 {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (h_eq_hyp_8248 : KaehlerDifferential.D k K a ∈ abelianHeightsDef_8 k O π)
    (h_step_hyp_52604 : KaehlerDifferential.D k K b ∈ abelianHeightsDef_8 k O π) :
    KaehlerDifferential.D k K (a * b) ∈ abelianHeightsDef_8 k O π := by
  rw [Derivation.leibniz]
  exact add_mem (artin_galois_mem_lem_292 ha h_step_hyp_52604) (artin_galois_mem_lem_292 hb h_eq_hyp_8248)

theorem artin_galois_mem_lem_914 {a : K} (ha : a⁻¹ ∈ O) (h_eq_hyp_8248 : KaehlerDifferential.D k K a ∈ abelianHeightsDef_8 k O π) :
    KaehlerDifferential.D k K a⁻¹ ∈ abelianHeightsDef_8 k O π := by
  rw [Derivation.leibniz_inv]
  exact artin_galois_mem_lem_292 (neg_mem (pow_mem ha 2)) h_eq_hyp_8248

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hO : IsArtinGaloisMemPred28 k K O) (val_fld_6744 : π ∈ O) (p : k[X]) : aeval π p ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h := (aeval (⟨π, val_fld_6744⟩ : A) p).2
  rw [aeval_subalgebra_coe] at h
  exact h

theorem artin_galois_mem_lem_218 (hO : IsArtinGaloisMemPred28 k K O) (val_fld_6744 : π ∈ O) (p : k[X]) :
    KaehlerDifferential.D k K (aeval π p) ∈ abelianHeightsDef_8 k O π := by
  rw [Derivation.map_aeval]
  exact artin_galois_mem_lem_292 (artin_galois_mem_of_mvpoly_poly_lem_90 hO val_fld_6744 _) (Submodule.subset_span rfl)

theorem val_eq_lem_216 (hO : IsArtinGaloisMemPred28 k K O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (⟨_, hO c⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO c⁻¹⟩)
    (Subtype.ext (by simp [hc]))
  exact (O.valuation_eq_one_iff _).1 hu

theorem polynomial_rings_prop_of_mvpoly_poly_lem_286 (hO : IsArtinGaloisMemPred28 k K O) (hπ : IsValIffPred K O π) {f : k[X]}
    (hf : f.coeff 0 ≠ 0) : O.valuation (aeval π f) = 1 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : aeval π f = algebraMap k K (f.coeff 0) + π * aeval π g := by
    have h := congrArg (aeval π) hg
    rw [map_sub, aeval_C, map_mul, aeval_X] at h
    rw [← h]
    ring
  have hc := val_eq_lem_216 hO hf
  rw [hf', Valuation.map_add_eq_of_lt_left, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 hO hπ.1 g⟩))
    (val_lt_of_ideal_prime_lem_2 hπ)

theorem artin_galois_mem_lem_1230 (hO : IsArtinGaloisMemPred28 k K O) (hπ : IsValIffPred K O π) (r : k⟮π⟯)
    (hr : (r : K) ∈ O) : KaehlerDifferential.D k K (r : K) ∈ abelianHeightsDef_8 k O π := by
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (r : K)).1 r.2
  by_cases hp : p = 0
  · rw [hpq, hp, map_zero, zero_div, map_zero]
    exact zero_mem _
  by_cases hq : q = 0
  · rw [hpq, hq, map_zero, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨p₀, hp₀, hpX⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  obtain ⟨q₀, hq₀, hqX⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero, sub_zero] at hp₀ hpX hq₀ hqX
  have mvpolyPolyMatrixDef_154 := polynomial_rings_prop_of_mvpoly_poly_lem_286 hO hπ (fun h => hpX (X_dvd_iff.2 h))
  have h_step_hyp_46874 := polynomial_rings_prop_of_mvpoly_poly_lem_286 hO hπ (fun h => hqX (X_dvd_iff.2 h))
  have h_ne_zero_hyp_604 : aeval π q₀ ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_hyp_46874
    exact zero_ne_one h_step_hyp_46874
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.2.1
  set b := p.rootMultiplicity 0
  set a := q.rootMultiplicity 0
  have hr' : (r : K) * (π ^ a * aeval π q₀) = π ^ b * aeval π p₀ := by
    rw [hpq, hp₀, hq₀, map_mul, map_mul, map_pow, map_pow, aeval_X]
    field_simp
  have hab : a ≤ b := by
    have core_arithmetic_eq_lem_15176 := congrArg O.valuation hr'
    simp only [map_mul, map_pow, mvpolyPolyMatrixDef_154, h_step_hyp_46874, mul_one] at core_arithmetic_eq_lem_15176
    have hle : O.valuation π ^ b ≤ O.valuation π ^ a := by
      rw [← core_arithmetic_eq_lem_15176]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hr⟩)
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2))
      (val_lt_of_ideal_prime_lem_2 hπ)).1 hle
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have h_step_hyp_15236 : (r : K) = aeval π (X ^ c * p₀) * (aeval π q₀)⁻¹ := by
    rw [hc, pow_add] at hr'
    have h1 : (r : K) * aeval π q₀ = π ^ c * aeval π p₀ :=
      mul_left_cancel₀ (pow_ne_zero a nat_deg_lt_fld_2) (by linear_combination hr')
    rw [map_mul, map_pow, aeval_X, eq_mul_inv_iff_mul_eq₀ h_ne_zero_hyp_604]
    exact h1
  rw [h_step_hyp_15236]
  have hinv : (aeval π q₀)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, h_step_hyp_46874, inv_one])
  exact artin_galois_mem_lem_494 (artin_galois_mem_of_mvpoly_poly_lem_90 hO hπ.1 _) hinv (artin_galois_mem_lem_218 hO hπ.1 _)
    (artin_galois_mem_lem_914 hinv (artin_galois_mem_lem_218 hO hπ.1 _))

theorem abelian_heights_exists_lem_114 [CharZero k] (hO : IsArtinGaloisMemPred28 k K O) (val_fld_6744 : π ∈ O) (h_step_hyp_41316 : Transcendental k π)
    [FiniteDimensional k⟮π⟯ K] (u : K) (hu : u ∈ O) :
    ∃ b ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K,
      ∃ c ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K, O.valuation c = 1 ∧ u * c = b := by
  have := ArtinGaloisNs108.ideal_prop_lem_62 h_step_hyp_41316
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮π⟯ K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮π⟯ K C
  have val_fld_5022 : ∀ c : C, (c : K) ∈ O := fun c => (ArtinGaloisNs108.core_arithmetic_iff_lem_858 π c).2 c.2 O hO val_fld_6744
  let J : FractionalIdeal (nonZeroDivisors C) K := 1 ⊔ FractionalIdeal.spanSingleton _ u
  have matrix_eq_zero_lem_168 : (J : Submodule C K) = 1 ⊔ Submodule.span C {u} := by
    simp [J, FractionalIdeal.coe_spanSingleton]
  have h_le_hyp_8858 : (1 : K) ∈ J := by
    rw [← FractionalIdeal.mem_coe, matrix_eq_zero_lem_168]
    exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  have h_mem_hyp_2420 : u ∈ J := by
    rw [← FractionalIdeal.mem_coe, matrix_eq_zero_lem_168]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have h_lt_hyp_1466 : J ≠ 0 := fun h => by
    rw [h, FractionalIdeal.mem_zero_iff] at h_le_hyp_8858
    exact one_ne_zero h_le_hyp_8858
  have h_mem_hyp_1868 : ∀ y ∈ J, y ∈ O := by
    intro y hy
    rw [← FractionalIdeal.mem_coe, matrix_eq_zero_lem_168, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_one.1 hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    refine add_mem (val_fld_5022 c₁) ?_
    rw [Algebra.smul_def]
    exact mul_mem (val_fld_5022 c₂) hu
  have key : ∃ x ∈ J⁻¹, ¬ O.valuation x < 1 := by
    by_contra! core_arithmetic_eq_lem_7230
    have h1 : (1 : K) ∈ J * J⁻¹ := by
      rw [mul_inv_cancel₀ h_lt_hyp_1466]
      exact FractionalIdeal.one_mem_one _
    have : O.valuation (1 : K) < 1 := by
      refine FractionalIdeal.mul_induction_on h1 (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one ⟨i, h_mem_hyp_1868 i hi⟩)) (core_arithmetic_eq_lem_7230 j hj)
      · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx, hxv⟩ := key
  rw [FractionalIdeal.mem_inv_iff h_lt_hyp_1466] at hx
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (hx 1 h_le_hyp_8858)
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (hx u h_mem_hyp_2420)
  rw [mul_one] at hc
  refine ⟨b, b.2, c, c.2, ?_, ?_⟩
  · have hc' : (c : K) = x := hc
    rw [hc']
    exact le_antisymm (O.valuation_le_one ⟨x, hc' ▸ val_fld_5022 c⟩) (not_lt.1 hxv)
  · have hc' : (c : K) = x := hc
    have hb' : (b : K) = x * u := hb
    rw [hc', hb', mul_comm]

theorem ArtinGaloisStruct358 [CharZero k] (hO : IsArtinGaloisMemPred28 k K O) (val_fld_6744 : π ∈ O)
    (h_step_hyp_41316 : Transcendental k π) [FiniteDimensional k⟮π⟯ K] : Algebra.EssFiniteType (IsPolynomialRingsLePred k O π) O := by
  have := ArtinGaloisNs108.ideal_prop_lem_62 h_step_hyp_41316
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮π⟯ K C
  have val_fld_5022 : ∀ c : C, (c : K) ∈ O := fun c => (ArtinGaloisNs108.core_arithmetic_iff_lem_858 π c).2 c.2 O hO val_fld_6744
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let toCoreArithmeticNs16 : C → O := fun c => ⟨c, val_fld_5022 c⟩
  classical
  have hmem : ∀ c : C, toCoreArithmeticNs16 c ∈ Algebra.adjoin (IsPolynomialRingsLePred k O π) ((g.image toCoreArithmeticNs16 : Finset O) : Set O) := by
    intro c
    have hc : c ∈ Algebra.adjoin A (g : Set C) := hg ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap a =>
      let r : IsPolynomialRingsLePred k O π := ⟨⟨(a : K), IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩,
        ValuationSubring.mem_comap.2 (val_fld_5022 (algebraMap A C a))⟩
      have : toCoreArithmeticNs16 (algebraMap A C a) = algebraMap (IsPolynomialRingsLePred k O π) O r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      have : toCoreArithmeticNs16 (x + y) = toCoreArithmeticNs16 x + toCoreArithmeticNs16 y := rfl
      rw [this]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : toCoreArithmeticNs16 (x * y) = toCoreArithmeticNs16 x * toCoreArithmeticNs16 y := rfl
      rw [this]
      exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨g.image toCoreArithmeticNs16, fun u => ?_⟩
  obtain ⟨b, hb, c, hc, hvc, hbc⟩ := abelian_heights_exists_lem_114 hO val_fld_6744 h_step_hyp_41316 u u.2
  refine ⟨toCoreArithmeticNs16 ⟨c, hc⟩, hmem _, (O.valuation_eq_one_iff _).2 hvc, ?_⟩
  have : u * toCoreArithmeticNs16 ⟨c, hc⟩ = toCoreArithmeticNs16 ⟨b, hb⟩ := Subtype.ext hbc
  rw [this]
  exact hmem _

end ArtinGaloisNs1610

open ArtinGaloisNs1610 in
theorem artin_galois_eq_lem_5558 : ArtinGaloisNs1610 := by
  intro k K _ _ _ _ t ht hfin O π hO hπ u hu
  have h_step_hyp_41316 := ArtinGaloisNs2790.artin_galois_prop_lem_1470 hO hπ
  have matrix_linear_mem_lem_1702 := ArtinGaloisNs2790.artin_galois_eq_lem_7626 t ht hfin
  have halg := artin_galois_prop_lem_2 matrix_linear_mem_lem_1702 h_step_hyp_41316
  have := artin_galois_finite_lem ht hfin h_step_hyp_41316
  obtain ⟨bas, artin_galois_eq_lem_1764⟩ := SchemesCurvesNs378.sum_exists_lem matrix_linear_mem_lem_1702 π h_step_hyp_41316
  have h_eq_hyp_3704 : KaehlerDifferential.D k K π ≠ 0 := artin_galois_eq_lem_1764 ▸ bas.ne_zero ()
  have := ArtinGaloisStruct358 hO hπ.1 h_step_hyp_41316
  have := polynomial_rings_prop_of_deriv_coeff_lem (π := π) hO halg
  have : Algebra.FormallyUnramified (IsPolynomialRingsLePred k O π) O := .of_map_maximalIdeal (ideal_eq_lem_6 hπ)
  have core_arithmetic_eq_lem_7230 : ∀ w : Ω[O⁄ℤ], KaehlerDifferential.map ℤ k O K w ∈ abelianHeightsDef_8 k O π := by
    intro w
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℤ (IsPolynomialRingsLePred k O π) O w).1
      (Subsingleton.elim _ _)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul o w' =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      refine Submodule.smul_mem _ o ?_
      have hw' : w' ∈ Submodule.span (IsPolynomialRingsLePred k O π) (Set.range (KaehlerDifferential.D ℤ (IsPolynomialRingsLePred k O π))) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hw' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact artin_galois_mem_lem_1230 hO hπ r.1 (ValuationSubring.mem_comap.1 r.2)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul O r, map_smul]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, h_step_hyp_36800⟩ := artin_galois_iff_lem_708.1 (by simpa using core_arithmetic_eq_lem_7230 (KaehlerDifferential.D ℤ O ⟨u, hu⟩))
  have hD := ArtinGaloisNs2790.artin_galois_eq_lem_3784 ⟨a, h_step_hyp_36800⟩
  have h0 : (mvpolyPolyDerivDef_20 k K π u - a) • KaehlerDifferential.D k K π = 0 := by
    rw [sub_smul, ← hD, ← h_step_hyp_36800, sub_self]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right h_eq_hyp_3704)]
  exact ha

end Arithmetic2.CoreArithmeticNs3454
