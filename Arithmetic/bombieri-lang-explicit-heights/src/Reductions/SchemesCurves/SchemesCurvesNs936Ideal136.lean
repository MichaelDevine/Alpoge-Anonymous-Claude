import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.DerivationSchemesCurves930
import Reductions.MatrixLinear.IsRegularLocalRingIdealSubmoduleCard
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

namespace SchemesCurvesNs936

noncomputable def idealDef_136 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (MvpolyPolyStruct218 k m) S] (J : Finset (Fin m)) : Ideal S :=
  Ideal.span (schemesCurvesDef_648 k m S '' (J : Set (Fin m)))

theorem ideal_eq_lem_432 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (MvpolyPolyStruct218 k m) S] (J : Finset (Fin m)) :
    idealDef_136 k m S J = Ideal.span (schemesCurvesDef_648 k m S '' (J : Set (Fin m))) :=
  rfl

theorem schemes_curves_mem_lem_146 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S] (J : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ J) : schemesCurvesDef_648 k m S j ∈ idealDef_136 k m S J :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

theorem schemes_curves_le_of_ideal_lem_112 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (MvpolyPolyStruct218 k m) S] (J : Finset (Fin m)) (I : Ideal S)
    (hI : ∀ j ∈ J, schemesCurvesDef_648 k m S j ∈ I) : idealDef_136 k m S J ≤ I := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨j, hj, rfl⟩
  exact hI j (Finset.mem_coe.mp hj)

theorem ideal_eq_lem_298 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S] (J : Finset (Fin m)) :
    Ideal.map (algebraMap (MvpolyPolyStruct218 k m) S) (mvpolyPolyIdealDef_56 k m J) =
      idealDef_136 k m S J := by
  rw [ideal_eq_lem_432, mvpoly_poly_ideal_eq_lem_28, Ideal.map_span, Set.image_image]
  rfl

@[reducible] noncomputable def mvpolyPolyCardDef_22 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S] (J : Finset (Fin m)) :
    Algebra (MvPolynomial (ULift.{u} (Fin (m - J.card))) k) (S ⧸ idealDef_136 k m S J) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (idealDef_136 k m S J)).comp
      (algebraMap (MvpolyPolyStruct218 k m) S)).comp (mvpolyPolyCardDef_8 k m J).toRingHom)

private theorem schemes_curves_prop_lem_1228 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (MvpolyPolyStruct218 k m) S] [Algebra.Etale (MvpolyPolyStruct218 k m) S] :
    (algebraMap (MvpolyPolyStruct218 k m) S).Etale := by
  have hiff : (algebraMap (MvpolyPolyStruct218 k m) S).toAlgebra
      = (inferInstance : Algebra (MvpolyPolyStruct218 k m) S) :=
    Algebra.algebra_ext _ _ fun r => rfl
  show @Algebra.Etale _ _ _ _ (algebraMap (MvpolyPolyStruct218 k m) S).toAlgebra
  rw [hiff]
  infer_instance

theorem ideal_prop_of_prime_lem_8 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S]
    [Algebra.Etale (MvpolyPolyStruct218 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, schemesCurvesDef_648 k m S j ∈ q) :
    IsRegularLocalRing
      (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S J)) := by
  classical
  have hIq : idealDef_136 k m S J ≤ q := schemes_curves_le_of_ideal_lem_112 k m S J q matrix_eq_zero_lem_168
  have hq' : (Ideal.map (Ideal.Quotient.mk (idealDef_136 k m S J)) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIq)
  let h_step_hyp_48046 : Algebra (MvpolyPolyStruct218 k (m - J.card)) (S ⧸ idealDef_136 k m S J) :=
    mvpolyPolyCardDef_22 k m S J
  have : Algebra.Etale (MvpolyPolyStruct218 k (m - J.card)) (S ⧸ idealDef_136 k m S J) :=
    ideal_prop_of_mvpoly_poly_lem k m J (algebraMap (MvpolyPolyStruct218 k m) S)
      (schemes_curves_prop_lem_1228 k m S) (idealDef_136 k m S J)
      (ideal_eq_lem_298 k m S J).symm
  have h2 : Submonoid.map (Ideal.Quotient.mk (idealDef_136 k m S J)) q.primeCompl
      = (Ideal.map (Ideal.Quotient.mk (idealDef_136 k m S J)) q).primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩ hcon
      refine hb ((Ideal.mem_quotient_iff_mem hIq).mp ?_)
      rw [hba]
      exact hcon
    · intro ha
      exact ⟨a, fun hq => ha ((Ideal.mem_quotient_iff_mem hIq).mpr hq), rfl⟩
  have hloc : IsLocalization
      (Submonoid.map (Ideal.Quotient.mk (idealDef_136 k m S J)) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S J)) :=
    inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (S ⧸ idealDef_136 k m S J) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S J)))
  have : IsLocalization (Ideal.map (Ideal.Quotient.mk (idealDef_136 k m S J)) q).primeCompl
      (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S J)) := h2 ▸ hloc
  exact schemes_curves_prop_of_ideal_prime_lem_16 k (m - J.card)
    (S ⧸ idealDef_136 k m S J)
    (Ideal.map (Ideal.Quotient.mk (idealDef_136 k m S J)) q)
    (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S J))

private theorem ideal_prop_of_prime_lem_2 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (MvpolyPolyStruct218 k m) S] [Algebra.Etale (MvpolyPolyStruct218 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J' : Finset (Fin m))
    (hJ' : ∀ i ∈ J', schemesCurvesDef_648 k m S i ∈ q) (j : Fin m) (hj : j ∉ J') :
    algebraMap S A (schemesCurvesDef_648 k m S j) ∉
      IsLocalRing.maximalIdeal A ^ 2 ⊔ Ideal.map (algebraMap S A) (idealDef_136 k m S J') := by
  classical
  let h_step_hyp_26508 : Algebra k S := ((algebraMap (MvpolyPolyStruct218 k m) S).comp
    (algebraMap k (MvpolyPolyStruct218 k m))).toAlgebra
  have : IsScalarTower k (MvpolyPolyStruct218 k m) S := IsScalarTower.of_algebraMap_eq' rfl
  let h_step_hyp_34932 : Algebra k A := ((algebraMap S A).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation k S S :=
    SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  let complex_analytic_eq_lem_248 : Derivation k A A := D.schemesCurvesDef_26 q.primeCompl
  have hDA : ∀ s : S, complex_analytic_eq_lem_248 (algebraMap S A s) = algebraMap S A (D s) :=
    Derivation.schemes_curves_prop_lem_58 D q.primeCompl
  have h_coeff_ne_zero_hyp_14 : D (schemesCurvesDef_648 k m S j) = 1 :=
    SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  have h_finrank_ne_zero_hyp_2 : ∀ i : Fin m, i ≠ j → D (schemesCurvesDef_648 k m S i) = 0 := by
    intro i coeff_ne_zero_of_val_lem
    have mvpoly_poly_ideal_exists_lem_42 : (ULift.up.{u} j) ≠ ULift.up.{u} i := fun h => coeff_ne_zero_of_val_lem (congrArg ULift.down h).symm
    exact SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin m)) S
      (ULift.up.{u} j) (ULift.up.{u} i) mvpoly_poly_ideal_exists_lem_42
  have h_step_hyp_57948 : Ideal.map (algebraMap S A) (idealDef_136 k m S J')
      = Ideal.span ((fun i : Fin m => algebraMap S A (schemesCurvesDef_648 k m S i)) ''
        (J' : Set (Fin m))) := by
    rw [ideal_eq_lem_432, Ideal.map_span, Set.image_image]
  have h_ideal_hyp_88 : Ideal.span ((fun i : Fin m => algebraMap S A (schemesCurvesDef_648 k m S i)) ''
      (J' : Set (Fin m))) ≤ IsLocalRing.maximalIdeal A := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, hi, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (schemesCurvesDef_648 k m S i)
      inferInstance).mpr (hJ' i (Finset.mem_coe.mp hi))
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hsq : IsLocalRing.maximalIdeal A ^ 2
      = IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := sq _
  rw [hsq] at ha
  have h_eq_hyp_8248 : complex_analytic_eq_lem_248 a ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro p hp r hr
      rw [complex_analytic_eq_lem_248.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hr)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  rw [h_step_hyp_57948] at hb
  have h_step_hyp_52604 : complex_analytic_eq_lem_248 b ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro z ⟨i, hi, rfl⟩
      rw [hDA, h_finrank_ne_zero_hyp_2 i (by rintro rfl; exact hj (Finset.mem_coe.mp hi)), map_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356
      rw [map_add]
      exact add_mem polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356
    · intro c x hx polynomialRingsDef_452
      have hxm : x ∈ IsLocalRing.maximalIdeal A := h_ideal_hyp_88 hx
      rw [smul_eq_mul, complex_analytic_eq_lem_248.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ polynomialRingsDef_452) (Ideal.mul_mem_right _ _ hxm)
  have matrix_linear_le_lem_796 : complex_analytic_eq_lem_248 (algebraMap S A (schemesCurvesDef_648 k m S j)) = 1 := by
    rw [hDA, h_coeff_ne_zero_hyp_14, map_one]
  rw [← hab, map_add] at matrix_linear_le_lem_796
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← matrix_linear_le_lem_796]
    exact add_mem h_eq_hyp_8248 h_step_hyp_52604
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem ideal_card_eq_of_prime_lem (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S]
    [Algebra.Etale (MvpolyPolyStruct218 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, schemesCurvesDef_648 k m S j ∈ q) :
    ringKrullDim (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S J)) +
        (J.card : WithBot ℕ∞) = ringKrullDim A := by
  classical
  have : IsRegularLocalRing A := schemes_curves_prop_of_ideal_prime_lem_16 k m S q A
  revert matrix_eq_zero_lem_168
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have h0 : Ideal.map (algebraMap S A) (idealDef_136 k m S (∅ : Finset (Fin m))) = ⊥ := by
        rw [ideal_eq_lem_432]
        simp
      have det_exists_lem_30 : (⊥ : Ideal A) = RingHom.ker (RingHom.id A) := by
        ext a
        simp [RingHom.mem_ker]
      have e : (A ⧸ (⊥ : Ideal A)) ≃+* A :=
        (Ideal.quotEquivOfEq det_exists_lem_30).trans
          (RingHom.quotientKerEquivOfSurjective
            (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩))
      rw [h0, ringKrullDim_eq_of_ringEquiv e]
      simp
  | @insert j J' h_mem_hyp_632 ih =>
      intro matrix_eq_zero_lem_168
      have hJ' : ∀ i ∈ J', schemesCurvesDef_648 k m S i ∈ q := fun i hi =>
        matrix_eq_zero_lem_168 i (Finset.mem_insert_of_mem hi)
      have h_mem_hyp_2638 : schemesCurvesDef_648 k m S j ∈ q := matrix_eq_zero_lem_168 j (Finset.mem_insert_self _ _)
      set I' := Ideal.map (algebraMap S A) (idealDef_136 k m S J') with hI'
      have hR : IsRegularLocalRing (A ⧸ I') :=
        ideal_prop_of_prime_lem_8 k m S q A J' hJ'
      set y : A := algebraMap S A (schemesCurvesDef_648 k m S j) with hy
      have h_mem_hyp_2722 : Ideal.map (algebraMap S A) (idealDef_136 k m S (insert j J'))
          = I' ⊔ Ideal.span {y} := by
        rw [hI', hy, ideal_eq_lem_432, ideal_eq_lem_432, Finset.coe_insert,
          Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
          Set.image_singleton]
        exact sup_comm _ _
      have h_mem_hyp_2074 : Ideal.map (Ideal.Quotient.mk I') (Ideal.span {y})
          = Ideal.span {Ideal.Quotient.mk I' y} := by
        rw [Ideal.map_span, Set.image_singleton]
      have e := (Ideal.quotEquivOfEq h_mem_hyp_2074.symm).trans
        (DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span {y}))
      have h_le_hyp_11756 : ringKrullDim
          (A ⧸ Ideal.map (algebraMap S A) (idealDef_136 k m S (insert j J')))
          = ringKrullDim ((A ⧸ I') ⧸ Ideal.span {Ideal.Quotient.mk I' y}) := by
        rw [h_mem_hyp_2722]
        exact (ringKrullDim_eq_of_ringEquiv e).symm
      have h_ideal_hyp_16 : IsLocalRing.maximalIdeal (A ⧸ I')
          = Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A) :=
        (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I')
          Ideal.Quotient.mk_surjective).symm
      have hy1 : Ideal.Quotient.mk I' y ∈ IsLocalRing.maximalIdeal (A ⧸ I') := by
        rw [h_ideal_hyp_16, hy]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q (schemesCurvesDef_648 k m S j)
            inferInstance).mpr h_mem_hyp_2638)
      have hy2 : Ideal.Quotient.mk I' y ∉ IsLocalRing.maximalIdeal (A ⧸ I') ^ 2 := by
        rw [h_ideal_hyp_16, ← Ideal.map_pow]
        intro hcon
        have h_ideal_mem_hyp_42 : y ∈ Ideal.comap (Ideal.Quotient.mk I')
            (Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A ^ 2)) := hcon
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h_ideal_mem_hyp_42
        rw [hy, hI'] at h_ideal_mem_hyp_42
        exact ideal_prop_of_prime_lem_2 k m S q A J' hJ' j h_mem_hyp_632 h_ideal_mem_hyp_42
      have core_arithmetic_exists_lem_630 :=
        IsRegularLocalRing.ideal_eq_lem_110 hy1 hy2
      rw [h_le_hyp_11756, Finset.card_insert_of_notMem h_mem_hyp_632]
      have hcard : (((J'.card + 1 : ℕ)) : WithBot ℕ∞) = 1 + (J'.card : WithBot ℕ∞) := by
        push_cast
        ring
      rw [hcard, ← add_assoc, core_arithmetic_exists_lem_630]
      exact ih hJ'

private theorem ideal_eq_lem_98 (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] :
    ∃ (n : ℕ) (z : Fin n → Q), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal Q ∧
      (n : WithBot ℕ∞) = ringKrullDim Q := by
  classical
  have : IsLocalRing Q := inferInstance
  have : IsNoetherianRing Q := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) :=
    inferInstance
  have h_surj_hyp_28 : Function.Surjective (algebraMap Q (IsLocalRing.ResidueField Q)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, rfl⟩
  set b := Module.finBasis (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) with hb
  have hsurj : Function.Surjective (IsLocalRing.maximalIdeal Q).toCotangent :=
    Ideal.toCotangent_surjective _
  choose w hw using fun i => hsurj (b i)
  have h_submodule_hyp_24 : Submodule.span Q (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (IsLocalRing.ResidueField Q) (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span hy
    · exact zero_mem _
    · intro y z _ _ hy hz
      exact add_mem hy hz
    · intro c y _ hy
      obtain ⟨c', rfl⟩ := h_surj_hyp_28 c
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hy
  have h_step_hyp_6472 : ⇑(IsLocalRing.maximalIdeal Q).toCotangent '' (Set.range w) = Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hw)
  have h_ne_hyp_8 : Submodule.span Q (Set.range w) = ⊤ := by
    refine IsLocalRing.CotangentSpace.map_eq_top_iff.mp ?_
    rw [Submodule.map_span, h_step_hyp_6472]
    exact h_submodule_hyp_24
  refine ⟨Module.finrank (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q),
    fun i => ((w i : Q)), ?_, ?_⟩
  · have h1 : Submodule.map (IsLocalRing.maximalIdeal Q).subtype
        (Submodule.span Q (Set.range w)) = Ideal.span (Set.range fun i => ((w i : Q))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, h_ne_hyp_8, Submodule.map_subtype_top]
  · exact (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp ‹_›

theorem ideal_exists_of_prime_lem_10 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S]
    [Algebra.Etale (MvpolyPolyStruct218 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, schemesCurvesDef_648 k m S j ∈ q) :
    ∃ (d : ℕ) (x : Fin d → S),
      (∀ i, x i ∈ q) ∧
      (∀ j ∈ J₀, ∃ i, x i = schemesCurvesDef_648 k m S j) ∧
      Ideal.span (Set.range fun i => algebraMap S A (x i)) = IsLocalRing.maximalIdeal A ∧
      (d : WithBot ℕ∞) = ringKrullDim A := by
  classical
  set I := Ideal.map (algebraMap S A) (idealDef_136 k m S J₀) with h_step_hyp_26416
  have hreg : IsRegularLocalRing (A ⧸ I) :=
    ideal_prop_of_prime_lem_8 k m S q A J₀ hJ₀
  have : IsLocalRing (A ⧸ I) := inferInstance
  obtain ⟨n, z, h_submodule_mem_hyp_74, h_step_hyp_45140⟩ := ideal_eq_lem_98 (A ⧸ I)
  have h_ideal_le_hyp_12 : I ≤ IsLocalRing.maximalIdeal A := by
    rw [h_step_hyp_26416]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro s hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q s inferInstance).mpr
      (schemes_curves_le_of_ideal_lem_112 k m S J₀ q hJ₀ hs)
  have h_ideal_hyp_8 : IsLocalRing.maximalIdeal (A ⧸ I)
      = Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).symm
  choose a ha using fun i : Fin n => Ideal.Quotient.mk_surjective (z i)
  have h_mem_hyp_2806 : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine (Ideal.mem_quotient_iff_mem h_ideal_le_hyp_12).mp ?_
    rw [← h_ideal_hyp_8, ha i, ← h_submodule_mem_hyp_74]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose IsMvpolyPolyCoeffNeZeroPred log_height_finrank_eq_zero_of_mvpoly_poly_lem using fun i : Fin n => IsLocalization.surj (M := q.primeCompl) (a i)
  have hsq : ∀ i : Fin n, (IsMvpolyPolyCoeffNeZeroPred i).1 ∈ q := by
    intro i
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (IsMvpolyPolyCoeffNeZeroPred i).1 inferInstance).mp ?_
    rw [← log_height_finrank_eq_zero_of_mvpoly_poly_lem i]
    exact Ideal.mul_mem_right _ _ (h_mem_hyp_2806 i)
  refine ⟨J₀.card + n,
    Fin.append
      (fun i : Fin J₀.card => schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
      (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hJ₀ _ (J₀.equivFin.symm i).2
    · rw [Fin.append_right]
      exact hsq i
  · intro j hj
    refine ⟨Fin.castAdd n (J₀.equivFin ⟨j, hj⟩), ?_⟩
    rw [Fin.append_left, Equiv.symm_apply_apply]
  · have hxq : ∀ i : Fin (J₀.card + n),
        Fin.append
          (fun i : Fin J₀.card =>
            schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1) i ∈ q := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hJ₀ _ (J₀.equivFin.symm i).2
      · rw [Fin.append_right]
        exact hsq i
    have h_le_hyp_6890 : Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1) i)) ≤ IsLocalRing.maximalIdeal A := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _ inferInstance).mpr (hxq i)
    have h_subset_hyp_46 : I ≤ Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1) i)) := by
      rw [h_step_hyp_26416, ideal_eq_lem_432, Ideal.map_span, Set.image_image]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd n (J₀.equivFin ⟨j, Finset.mem_coe.mp hj⟩), ?_⟩
      refine congrArg (algebraMap S A) ?_
      rw [Fin.append_left, Equiv.symm_apply_apply]
    refine le_antisymm h_le_hyp_6890 ?_
    intro y hy
    refine (Ideal.mem_quotient_iff_mem h_subset_hyp_46).mp ?_
    have hz : ∀ i : Fin n, z i ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1) i))) := by
      intro i
      have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S A ((IsMvpolyPolyCoeffNeZeroPred i).2 : S))) :=
        (IsLocalization.map_units A ((IsMvpolyPolyCoeffNeZeroPred i).2)).map (Ideal.Quotient.mk I)
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := isUnit_iff_exists_inv.mp hunit
      have hmem : Ideal.Quotient.mk I (algebraMap S A ((IsMvpolyPolyCoeffNeZeroPred i).1))
          ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
            algebraMap S A (Fin.append
              (fun i : Fin J₀.card =>
                schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
              (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1) i))) := by
        refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.natAdd J₀.card i, ?_⟩)
        exact congrArg (algebraMap S A) (Fin.append_right _ _ i)
      have heq : Ideal.Quotient.mk I (algebraMap S A ((IsMvpolyPolyCoeffNeZeroPred i).1))
          = z i * Ideal.Quotient.mk I (algebraMap S A ((IsMvpolyPolyCoeffNeZeroPred i).2 : S)) := by
        rw [← log_height_finrank_eq_zero_of_mvpoly_poly_lem i, map_mul, ha i]
      have hzi : z i = Ideal.Quotient.mk I (algebraMap S A ((IsMvpolyPolyCoeffNeZeroPred i).1)) * v := by
        rw [heq, mul_assoc, core_arithmetic_eq_lem_15176, mul_one]
      rw [hzi]
      exact Ideal.mul_mem_right _ _ hmem
    have matrix_linear_iff_lem_194 : IsLocalRing.maximalIdeal (A ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span (Set.range fun i =>
          algebraMap S A (Fin.append
            (fun i : Fin J₀.card =>
              schemesCurvesDef_648 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
            (fun i : Fin n => (IsMvpolyPolyCoeffNeZeroPred i).1) i))) := by
      rw [← h_submodule_mem_hyp_74]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hz i
    refine matrix_linear_iff_lem_194 ?_
    rw [h_ideal_hyp_8]
    exact Ideal.mem_map_of_mem _ hy
  · have h2 := ideal_card_eq_of_prime_lem k m S q A J₀ hJ₀
    rw [← h_step_hyp_26416] at h2
    rw [← h2, ← h_step_hyp_45140, Nat.cast_add]
    exact add_comm _ _

end SchemesCurvesNs936
