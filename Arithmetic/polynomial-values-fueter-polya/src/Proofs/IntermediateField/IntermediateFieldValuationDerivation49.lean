module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPolyEq2
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHomIff2
public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
namespace AuxNs3611

open Polynomial IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_146 (aux_sym_6778 : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [aux_sym_6778]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg

theorem aux_lem_4701 (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯

theorem aux_lem_497 {t π : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K)
    (hπ : Transcendental k π) : FiniteDimensional k⟮π⟯ K := by
  have := aux_lem_146 (AuxNs6054.aux_eq_lem_12114 t ht hfin) hπ
  have := aux_lem_4701 (k := k) t
  have : Algebra.EssFiniteType k K := .comp k k⟮t⟯ K
  have : Algebra.EssFiniteType k⟮π⟯ K := .of_comp k k⟮π⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable (k) in
abbrev aux_sym_277 (O : ValuationSubring K) (π : K) : ValuationSubring k⟮π⟯ := O.comap (algebraMap k⟮π⟯ K)

variable (k) in
def ringHomAlgHomDef_40 (O : ValuationSubring K) (π : K) : aux_sym_277 k O π →+* O where
  toFun r := ⟨algebraMap k⟮π⟯ K r, ValuationSubring.mem_comap.1 r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

instance (O : ValuationSubring K) (π : K) : Algebra (aux_sym_277 k O π) O := (ringHomAlgHomDef_40 k O π).toAlgebra

variable {O : ValuationSubring K} {π : K}

instance : IsLocalHom (algebraMap (aux_sym_277 k O π) O) := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_left_inv
  have hK : (w : K) * algebraMap k⟮π⟯ K r = 1 := congrArg Subtype.val hw
  have hr0 : (r : k⟮π⟯) ≠ 0 := by
    rintro h
    rw [h, map_zero, mul_zero] at hK
    exact zero_ne_one hK
  have hinv : (r : k⟮π⟯)⁻¹ ∈ aux_sym_277 k O π := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_left hK]
    exact w.2
  exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hr0))

theorem aux_lt_lem_218 (hπ : auxDef_7 K O π) : O.valuation π < 1 :=
  (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩

theorem alg_hom_lem_6 (hπ : auxDef_7 K O π) :
    (maximalIdeal (aux_sym_277 k O π)).map (algebraMap (aux_sym_277 k O π) O) = maximalIdeal O := by
  let h_step_8696 : aux_sym_277 k O π := ⟨⟨π, mem_adjoin_simple_self k π⟩, ValuationSubring.mem_comap.2 hπ.1⟩
  have h_step_54064 : h_step_8696 ∈ maximalIdeal (aux_sym_277 k O π) := by
    intro hu
    have hm : algebraMap (aux_sym_277 k O π) O h_step_8696 ∈ maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O _).2 (aux_lt_lem_218 hπ)
    exact hm (hu.map _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ x hx) fun x hx => ?_
  rw [ValuationSubring.valuation_lt_one_iff] at hx
  obtain ⟨y, hy, hxy⟩ := (hπ.2.2 x x.2).1 hx
  have : x = algebraMap (aux_sym_277 k O π) O h_step_8696 * ⟨y, hy⟩ := Subtype.ext hxy
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h_step_54064)

theorem aux_lem_14914 [CharZero k] (hO : algHomDef_96 k K O) :
    CharZero (ResidueField (aux_sym_277 k O π)) := by
  let f : k →+* aux_sym_277 k O π := (algebraMap k k⟮π⟯).codRestrict (aux_sym_277 k O π) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  exact charZero_of_injective_ringHom ((residue _).comp f).injective

theorem aux_lem_17607 (halg : Algebra.IsAlgebraic k⟮π⟯ K) (u : O) :
    IsAlgebraic (ResidueField (aux_sym_277 k O π)) (residue O u) := by
  obtain ⟨p, hp0, hpu⟩ := halg.isAlgebraic (u : K)
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => O.valuation (algebraMap k⟮π⟯ K (p.coeff j))) (nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := mem_support_iff.1 hi
  set q := p * C (p.coeff i)⁻¹ with hq
  have hqc : ∀ n, q.coeff n ∈ aux_sym_277 k O π := by
    intro n
    rw [ValuationSubring.mem_comap, hq, coeff_mul_C]
    apply ValuationSubring.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hn : n ∈ p.support
    · exact mul_inv_le_one_of_le₀ (hmax n hn) zero_le
    · rw [notMem_support_iff.1 hn]
      simp
  obtain ⟨q', hq'⟩ := (mem_lifts (f := (aux_sym_277 k O π).subtype) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hqc n⟩, rfl⟩)
  have h_step_42409 : q'.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (coeff · i) hq'
    simpa [coeff_map, hq, coeff_mul_C, hc] using h
  refine ⟨q'.map (residue _), fun h => ?_, ?_⟩
  · have h' := congrArg (coeff · i) h
    simp [coeff_map, h_step_42409] at h'
  · have h1 : (algebraMap (ResidueField (aux_sym_277 k O π)) (ResidueField O)).comp (residue _) =
        (residue O).comp (algebraMap (aux_sym_277 k O π) O) := RingHom.ext fun x => by simp
    have h2 : O.subtype.comp (algebraMap (aux_sym_277 k O π) O) =
        (algebraMap k⟮π⟯ K).comp (aux_sym_277 k O π).subtype := RingHom.ext fun _ => rfl
    have h3 : q'.eval₂ (algebraMap (aux_sym_277 k O π) O) u = 0 := by
      apply Subtype.ext
      have h := Polynomial.hom_eval₂ q' (algebraMap (aux_sym_277 k O π) O) O.subtype u
      rw [h2, ← eval₂_map, hq'] at h
      rw [ZeroMemClass.coe_zero]
      refine h.trans ?_
      rw [← aeval_def]
      change aeval (u : K) q = 0
      rw [hq, aeval_mul, hpu, zero_mul]
    rw [aeval_def, eval₂_map, h1, ← Polynomial.hom_eval₂, h3, map_zero]

theorem aux_lem_33469 [CharZero k] (hO : algHomDef_96 k K O) (halg : Algebra.IsAlgebraic k⟮π⟯ K) :
    Algebra.IsSeparable (ResidueField (aux_sym_277 k O π)) (ResidueField O) := by
  have := aux_lem_14914 (π := π) hO
  have : Algebra.IsAlgebraic (ResidueField (aux_sym_277 k O π)) (ResidueField O) :=
    ⟨fun x => by
      obtain ⟨u, rfl⟩ := residue_surjective x
      exact aux_lem_17607 halg u⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

variable (k) in
abbrev auxDef_164 (O : ValuationSubring K) (π : K) : Submodule O Ω[K⁄k] :=
  Submodule.span O {KaehlerDifferential.D k K π}

theorem aux_mem_lem_559 {a : K} (ha : a ∈ O) {w : Ω[K⁄k]} (hw : w ∈ auxDef_164 k O π) :
    a • w ∈ auxDef_164 k O π := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : O) hw
  rwa [← algebraMap_smul K] at h

theorem kaehler_iff_lem {w : Ω[K⁄k]} :
    w ∈ auxDef_164 k O π ↔ ∃ a ∈ O, w = a • KaehlerDifferential.D k K π := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, (algebraMap_smul K a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (algebraMap_smul K (⟨a, ha⟩ : O) _).symm⟩

theorem kaehler_mem_lem_2 {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (h_step_47264 : KaehlerDifferential.D k K a ∈ auxDef_164 k O π)
    (h_step_46571 : KaehlerDifferential.D k K b ∈ auxDef_164 k O π) :
    KaehlerDifferential.D k K (a * b) ∈ auxDef_164 k O π := by
  rw [Derivation.leibniz]
  exact add_mem (aux_mem_lem_559 ha h_step_46571) (aux_mem_lem_559 hb h_step_47264)

theorem kaehler_mem_lem_4 {a : K} (ha : a⁻¹ ∈ O) (h_step_47264 : KaehlerDifferential.D k K a ∈ auxDef_164 k O π) :
    KaehlerDifferential.D k K a⁻¹ ∈ auxDef_164 k O π := by
  rw [Derivation.leibniz_inv]
  exact aux_mem_lem_559 (neg_mem (pow_mem ha 2)) h_step_47264

theorem aux_sym_8037 (hO : algHomDef_96 k K O) (aux_sym_10996 : π ∈ O) (p : k[X]) : aeval π p ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h := (aeval (⟨π, aux_sym_10996⟩ : A) p).2
  rw [aeval_subalgebra_coe] at h
  exact h

theorem kaehler_aeval_mem_of_poly_lem (hO : algHomDef_96 k K O) (aux_sym_10996 : π ∈ O) (p : k[X]) :
    KaehlerDifferential.D k K (aeval π p) ∈ auxDef_164 k O π := by
  rw [Derivation.map_aeval]
  exact aux_mem_lem_559 (aux_sym_8037 hO aux_sym_10996 _) (Submodule.subset_span rfl)

theorem alg_hom_lem_98 (hO : algHomDef_96 k K O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (⟨_, hO c⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO c⁻¹⟩)
    (Subtype.ext (by simp [hc]))
  exact (O.valuation_eq_one_iff _).1 hu

theorem aeval_eq_lem_40 (hO : algHomDef_96 k K O) (hπ : auxDef_7 K O π) {f : k[X]}
    (hf : f.coeff 0 ≠ 0) : O.valuation (aeval π f) = 1 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : aeval π f = algebraMap k K (f.coeff 0) + π * aeval π g := by
    have h := congrArg (aeval π) hg
    rw [map_sub, aeval_C, map_mul, aeval_X] at h
    rw [← h]
    ring
  have hc := alg_hom_lem_98 hO hf
  rw [hf', Valuation.map_add_eq_of_lt_left, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, aux_sym_8037 hO hπ.1 g⟩))
    (aux_lt_lem_218 hπ)

theorem kaehler_mem_lem_5 (hO : algHomDef_96 k K O) (hπ : auxDef_7 K O π) (r : k⟮π⟯)
    (hr : (r : K) ∈ O) : KaehlerDifferential.D k K (r : K) ∈ auxDef_164 k O π := by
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
  have aux_sym_10432 := aeval_eq_lem_40 hO hπ (fun h => hpX (X_dvd_iff.2 h))
  have h_step_41411 := aeval_eq_lem_40 hO hπ (fun h => hqX (X_dvd_iff.2 h))
  have h_step_17208 : aeval π q₀ ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_41411
    exact zero_ne_one h_step_41411
  have aux_sym_5293 : π ≠ 0 := hπ.2.1
  set b := p.rootMultiplicity 0
  set a := q.rootMultiplicity 0
  have hr' : (r : K) * (π ^ a * aeval π q₀) = π ^ b * aeval π p₀ := by
    rw [hpq, hp₀, hq₀, map_mul, map_mul, map_pow, map_pow, aeval_X]
    field_simp
  have hab : a ≤ b := by
    have aux_sym_6589 := congrArg O.valuation hr'
    simp only [map_mul, map_pow, aux_sym_10432, h_step_41411, mul_one] at aux_sym_6589
    have hle : O.valuation π ^ b ≤ O.valuation π ^ a := by
      rw [← aux_sym_6589]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hr⟩)
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_5293))
      (aux_lt_lem_218 hπ)).1 hle
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have h_step_13460 : (r : K) = aeval π (X ^ c * p₀) * (aeval π q₀)⁻¹ := by
    rw [hc, pow_add] at hr'
    have h1 : (r : K) * aeval π q₀ = π ^ c * aeval π p₀ :=
      mul_left_cancel₀ (pow_ne_zero a aux_sym_5293) (by linear_combination hr')
    rw [map_mul, map_pow, aeval_X, eq_mul_inv_iff_mul_eq₀ h_step_17208]
    exact h1
  rw [h_step_13460]
  have hinv : (aeval π q₀)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, h_step_41411, inv_one])
  exact kaehler_mem_lem_2 (aux_sym_8037 hO hπ.1 _) hinv (kaehler_aeval_mem_of_poly_lem hO hπ.1 _)
    (kaehler_mem_lem_4 hinv (kaehler_aeval_mem_of_poly_lem hO hπ.1 _))

theorem aux_lem_20534 [CharZero k] (hO : algHomDef_96 k K O) (aux_sym_10996 : π ∈ O) (h_step_36470 : Transcendental k π)
    [FiniteDimensional k⟮π⟯ K] (u : K) (hu : u ∈ O) :
    ∃ b ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K,
      ∃ c ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K, O.valuation c = 1 ∧ u * c = b := by
  have := aux_sym_431.aux_lem_19072 h_step_36470
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮π⟯ K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮π⟯ K C
  have aux_sym_8237 : ∀ c : C, (c : K) ∈ O := fun c => (aux_sym_431.aux_sym_9064 π c).2 c.2 O hO aux_sym_10996
  let J : FractionalIdeal (nonZeroDivisors C) K := 1 ⊔ FractionalIdeal.spanSingleton _ u
  have aux_sym_5952 : (J : Submodule C K) = 1 ⊔ Submodule.span C {u} := by
    simp [J, FractionalIdeal.coe_spanSingleton]
  have h_step_31738 : (1 : K) ∈ J := by
    rw [← FractionalIdeal.mem_coe, aux_sym_5952]
    exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  have h_step_31377 : u ∈ J := by
    rw [← FractionalIdeal.mem_coe, aux_sym_5952]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have h_step_35628 : J ≠ 0 := fun h => by
    rw [h, FractionalIdeal.mem_zero_iff] at h_step_31738
    exact one_ne_zero h_step_31738
  have h_step_23508 : ∀ y ∈ J, y ∈ O := by
    intro y hy
    rw [← FractionalIdeal.mem_coe, aux_sym_5952, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_one.1 hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    refine add_mem (aux_sym_8237 c₁) ?_
    rw [Algebra.smul_def]
    exact mul_mem (aux_sym_8237 c₂) hu
  have key : ∃ x ∈ J⁻¹, ¬ O.valuation x < 1 := by
    by_contra! aux_sym_3246
    have h1 : (1 : K) ∈ J * J⁻¹ := by
      rw [mul_inv_cancel₀ h_step_35628]
      exact FractionalIdeal.one_mem_one _
    have : O.valuation (1 : K) < 1 := by
      refine FractionalIdeal.mul_induction_on h1 (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one ⟨i, h_step_23508 i hi⟩)) (aux_sym_3246 j hj)
      · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx, hxv⟩ := key
  rw [FractionalIdeal.mem_inv_iff h_step_35628] at hx
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (hx 1 h_step_31738)
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (hx u h_step_31377)
  rw [mul_one] at hc
  refine ⟨b, b.2, c, c.2, ?_, ?_⟩
  · have hc' : (c : K) = x := hc
    rw [hc']
    exact le_antisymm (O.valuation_le_one ⟨x, hc' ▸ aux_sym_8237 c⟩) (not_lt.1 hxv)
  · have hc' : (c : K) = x := hc
    have hb' : (b : K) = x * u := hb
    rw [hc', hb', mul_comm]

theorem aux_lem_17775 [CharZero k] (hO : algHomDef_96 k K O) (aux_sym_10996 : π ∈ O)
    (h_step_36470 : Transcendental k π) [FiniteDimensional k⟮π⟯ K] : Algebra.EssFiniteType (aux_sym_277 k O π) O := by
  have := aux_sym_431.aux_lem_19072 h_step_36470
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮π⟯ K C
  have aux_sym_8237 : ∀ c : C, (c : K) ∈ O := fun c => (aux_sym_431.aux_sym_9064 π c).2 c.2 O hO aux_sym_10996
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let toAuxStruct4 : C → O := fun c => ⟨c, aux_sym_8237 c⟩
  classical
  have hmem : ∀ c : C, toAuxStruct4 c ∈ Algebra.adjoin (aux_sym_277 k O π) ((g.image toAuxStruct4 : Finset O) : Set O) := by
    intro c
    have hc : c ∈ Algebra.adjoin A (g : Set C) := hg ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap a =>
      let r : aux_sym_277 k O π := ⟨⟨(a : K), IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩,
        ValuationSubring.mem_comap.2 (aux_sym_8237 (algebraMap A C a))⟩
      have : toAuxStruct4 (algebraMap A C a) = algebraMap (aux_sym_277 k O π) O r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      have : toAuxStruct4 (x + y) = toAuxStruct4 x + toAuxStruct4 y := rfl
      rw [this]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : toAuxStruct4 (x * y) = toAuxStruct4 x * toAuxStruct4 y := rfl
      rw [this]
      exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨g.image toAuxStruct4, fun u => ?_⟩
  obtain ⟨b, hb, c, hc, hvc, hbc⟩ := aux_lem_20534 hO aux_sym_10996 h_step_36470 u u.2
  refine ⟨toAuxStruct4 ⟨c, hc⟩, hmem _, (O.valuation_eq_one_iff _).2 hvc, ?_⟩
  have : u * toAuxStruct4 ⟨c, hc⟩ = toAuxStruct4 ⟨b, hb⟩ := Subtype.ext hbc
  rw [this]
  exact hmem _

end AuxNs3611

open AuxNs3611 in
theorem aux_lem_17812 : AuxNs3611 := by
  intro k K _ _ _ _ t ht hfin O π hO hπ u hu
  have h_step_36470 := AuxNs6054.aux_lem_15054 hO hπ
  have aux_sym_6778 := AuxNs6054.aux_eq_lem_12114 t ht hfin
  have halg := aux_lem_146 aux_sym_6778 h_step_36470
  have := aux_lem_497 ht hfin h_step_36470
  obtain ⟨bas, aux_sym_2060⟩ := AuxNs2665.aux_lem_44 aux_sym_6778 π h_step_36470
  have h_step_21017 : KaehlerDifferential.D k K π ≠ 0 := aux_sym_2060 ▸ bas.ne_zero ()
  have := aux_lem_17775 hO hπ.1 h_step_36470
  have := aux_lem_33469 (π := π) hO halg
  have : Algebra.FormallyUnramified (aux_sym_277 k O π) O := .of_map_maximalIdeal (alg_hom_lem_6 hπ)
  have aux_sym_3246 : ∀ w : Ω[O⁄ℤ], KaehlerDifferential.map ℤ k O K w ∈ auxDef_164 k O π := by
    intro w
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℤ (aux_sym_277 k O π) O w).1
      (Subsingleton.elim _ _)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul o w' =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      refine Submodule.smul_mem _ o ?_
      have hw' : w' ∈ Submodule.span (aux_sym_277 k O π) (Set.range (KaehlerDifferential.D ℤ (aux_sym_277 k O π))) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hw' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact kaehler_mem_lem_5 hO hπ r.1 (ValuationSubring.mem_comap.1 r.2)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul O r, map_smul]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, h_step_32482⟩ := kaehler_iff_lem.1 (by simpa using aux_sym_3246 (KaehlerDifferential.D ℤ O ⟨u, hu⟩))
  have hD := AuxNs6054.kaehler_eq_lem_7 ⟨a, h_step_32482⟩
  have h0 : (auxDef_3016 k K π u - a) • KaehlerDifferential.D k K π = 0 := by
    rw [sub_smul, ← hD, ← h_step_32482, sub_self]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right h_step_21017)]
  exact ha

end aux_sym_5167.aux_sym_9420
