import Mathlib
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationKaehlerLinearMap
import Reductions.Submodule.FinrankSubmoduleLinIndepLe
import Reductions.Scheme.SchemeSheafIdeal8

universe u

namespace AuxNs6572

noncomputable def idealFinsetDef_3 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mvpolyDef_194 k m) S] (J : Finset (Fin m)) : Ideal S :=
  Ideal.span (mvpolyAlgHomDef_22 k m S '' (J : Set (Fin m)))

theorem ideal_eq_of_finset_lem_4 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mvpolyDef_194 k m) S] (J : Finset (Fin m)) :
    idealFinsetDef_3 k m S J = Ideal.span (mvpolyAlgHomDef_22 k m S '' (J : Set (Fin m))) :=
  rfl

theorem mem_of_finset_lem_36 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mvpolyDef_194 k m) S] (J : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ J) : mvpolyAlgHomDef_22 k m S j ∈ idealFinsetDef_3 k m S J :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

theorem le_of_ideal_finset_lem_5 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mvpolyDef_194 k m) S] (J : Finset (Fin m)) (I : Ideal S)
    (hI : ∀ j ∈ J, mvpolyAlgHomDef_22 k m S j ∈ I) : idealFinsetDef_3 k m S J ≤ I := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨j, hj, rfl⟩
  exact hI j (Finset.mem_coe.mp hj)

theorem ideal_alg_hom_of_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mvpolyDef_194 k m) S] (J : Finset (Fin m)) :
    Ideal.map (algebraMap (mvpolyDef_194 k m) S) (mvpolyIdealFinsetDef_5 k m J) =
      idealFinsetDef_3 k m S J := by
  rw [ideal_eq_of_finset_lem_4, mvpoly_ideal_of_finset_lem, Ideal.map_span, Set.image_image]
  rfl

@[reducible] noncomputable def mvpolyIdealRingHomDef_37 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S] (J : Finset (Fin m)) :
    Algebra (MvPolynomial (ULift.{u} (Fin (m - J.card))) k) (S ⧸ idealFinsetDef_3 k m S J) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (idealFinsetDef_3 k m S J)).comp
      (algebraMap (mvpolyDef_194 k m) S)).comp (mvpolyAlgHomFinsetDef_3 k m J).toRingHom)

private theorem alg_hom_lem_162 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mvpolyDef_194 k m) S] [Algebra.Etale (mvpolyDef_194 k m) S] :
    (algebraMap (mvpolyDef_194 k m) S).Etale := by
  have hiff : (algebraMap (mvpolyDef_194 k m) S).toAlgebra
      = (inferInstance : Algebra (mvpolyDef_194 k m) S) :=
    Algebra.algebra_ext _ _ fun r => rfl
  show @Algebra.Etale _ _ _ _ (algebraMap (mvpolyDef_194 k m) S).toAlgebra
  rw [hiff]
  infer_instance

theorem ideal_alg_hom_of_localization_lem_3 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S]
    [Algebra.Etale (mvpolyDef_194 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (aux_sym_5952 : ∀ j ∈ J, mvpolyAlgHomDef_22 k m S j ∈ q) :
    IsRegularLocalRing
      (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J)) := by
  classical
  have hIq : idealFinsetDef_3 k m S J ≤ q := le_of_ideal_finset_lem_5 k m S J q aux_sym_5952
  have hq' : (Ideal.map (Ideal.Quotient.mk (idealFinsetDef_3 k m S J)) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIq)
  let h_step_42503 : Algebra (mvpolyDef_194 k (m - J.card)) (S ⧸ idealFinsetDef_3 k m S J) :=
    mvpolyIdealRingHomDef_37 k m S J
  have : Algebra.Etale (mvpolyDef_194 k (m - J.card)) (S ⧸ idealFinsetDef_3 k m S J) :=
    ideal_of_mvpoly_ring_hom_lem k m J (algebraMap (mvpolyDef_194 k m) S)
      (alg_hom_lem_162 k m S) (idealFinsetDef_3 k m S J)
      (ideal_alg_hom_of_finset_lem k m S J).symm
  have h2 : Submonoid.map (Ideal.Quotient.mk (idealFinsetDef_3 k m S J)) q.primeCompl
      = (Ideal.map (Ideal.Quotient.mk (idealFinsetDef_3 k m S J)) q).primeCompl := by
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
      (Submonoid.map (Ideal.Quotient.mk (idealFinsetDef_3 k m S J)) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J)) :=
    inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (S ⧸ idealFinsetDef_3 k m S J) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J)))
  have : IsLocalization (Ideal.map (Ideal.Quotient.mk (idealFinsetDef_3 k m S J)) q).primeCompl
      (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J)) := h2 ▸ hloc
  exact of_ideal_localization_lem_4 k (m - J.card)
    (S ⧸ idealFinsetDef_3 k m S J)
    (Ideal.map (Ideal.Quotient.mk (idealFinsetDef_3 k m S J)) q)
    (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J))

private theorem ideal_local_ring_of_localization_lem (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mvpolyDef_194 k m) S] [Algebra.Etale (mvpolyDef_194 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J' : Finset (Fin m))
    (hJ' : ∀ i ∈ J', mvpolyAlgHomDef_22 k m S i ∈ q) (j : Fin m) (hj : j ∉ J') :
    algebraMap S A (mvpolyAlgHomDef_22 k m S j) ∉
      IsLocalRing.maximalIdeal A ^ 2 ⊔ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J') := by
  classical
  let h_step_23444 : Algebra k S := ((algebraMap (mvpolyDef_194 k m) S).comp
    (algebraMap k (mvpolyDef_194 k m))).toAlgebra
  have : IsScalarTower k (mvpolyDef_194 k m) S := IsScalarTower.of_algebraMap_eq' rfl
  let h_step_30798 : Algebra k A := ((algebraMap S A).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation k S S :=
    AuxNs1605.derivationDef_29 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  let aux_sym_2868 : Derivation k A A := D.derivationLocalizationSubmonoidDef q.primeCompl
  have hDA : ∀ s : S, aux_sym_2868 (algebraMap S A s) = algebraMap S A (D s) :=
    Derivation.alg_hom_eq_of_derivation_localization_lem_2 D q.primeCompl
  have h_step_14152 : D (mvpolyAlgHomDef_22 k m S j) = 1 :=
    AuxNs1605.aux_eq_lem_8308 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  have h_step_31870 : ∀ i : Fin m, i ≠ j → D (mvpolyAlgHomDef_22 k m S i) = 0 := by
    intro i aux_sym_8036
    have aux_sym_10764 : (ULift.up.{u} j) ≠ ULift.up.{u} i := fun h => aux_sym_8036 (congrArg ULift.down h).symm
    exact AuxNs1605.aux_eq_zero_lem_1106 k (ULift.{u} (Fin m)) S
      (ULift.up.{u} j) (ULift.up.{u} i) aux_sym_10764
  have h_step_51265 : Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J')
      = Ideal.span ((fun i : Fin m => algebraMap S A (mvpolyAlgHomDef_22 k m S i)) ''
        (J' : Set (Fin m))) := by
    rw [ideal_eq_of_finset_lem_4, Ideal.map_span, Set.image_image]
  have h_step_34498 : Ideal.span ((fun i : Fin m => algebraMap S A (mvpolyAlgHomDef_22 k m S i)) ''
      (J' : Set (Fin m))) ≤ IsLocalRing.maximalIdeal A := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, hi, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (mvpolyAlgHomDef_22 k m S i)
      inferInstance).mpr (hJ' i (Finset.mem_coe.mp hi))
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hsq : IsLocalRing.maximalIdeal A ^ 2
      = IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := sq _
  rw [hsq] at ha
  have h_step_47264 : aux_sym_2868 a ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro p hp r hr
      rw [aux_sym_2868.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hr)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  rw [h_step_51265] at hb
  have h_step_46571 : aux_sym_2868 b ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro z ⟨i, hi, rfl⟩
      rw [hDA, h_step_31870 i (by rintro rfl; exact hj (Finset.mem_coe.mp hi)), map_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy aux_sym_3843 aux_sym_10818
      rw [map_add]
      exact add_mem aux_sym_3843 aux_sym_10818
    · intro c x hx aux_sym_3843
      have hxm : x ∈ IsLocalRing.maximalIdeal A := h_step_34498 hx
      rw [smul_eq_mul, aux_sym_2868.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ aux_sym_3843) (Ideal.mul_mem_right _ _ hxm)
  have aux_sym_3753 : aux_sym_2868 (algebraMap S A (mvpolyAlgHomDef_22 k m S j)) = 1 := by
    rw [hDA, h_step_14152, map_one]
  rw [← hab, map_add] at aux_sym_3753
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← aux_sym_3753]
    exact add_mem h_step_47264 h_step_46571
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem ideal_alg_hom_eq_of_localization_lem_4 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S]
    [Algebra.Etale (mvpolyDef_194 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (aux_sym_5952 : ∀ j ∈ J, mvpolyAlgHomDef_22 k m S j ∈ q) :
    ringKrullDim (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J)) +
        (J.card : WithBot ℕ∞) = ringKrullDim A := by
  classical
  have : IsRegularLocalRing A := of_ideal_localization_lem_4 k m S q A
  revert aux_sym_5952
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have h0 : Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S (∅ : Finset (Fin m))) = ⊥ := by
        rw [ideal_eq_of_finset_lem_4]
        simp
      have aux_sym_5181 : (⊥ : Ideal A) = RingHom.ker (RingHom.id A) := by
        ext a
        simp [RingHom.mem_ker]
      have e : (A ⧸ (⊥ : Ideal A)) ≃+* A :=
        (Ideal.quotEquivOfEq aux_sym_5181).trans
          (RingHom.quotientKerEquivOfSurjective
            (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩))
      rw [h0, ringKrullDim_eq_of_ringEquiv e]
      simp
  | @insert j J' h_step_7750 ih =>
      intro aux_sym_5952
      have hJ' : ∀ i ∈ J', mvpolyAlgHomDef_22 k m S i ∈ q := fun i hi =>
        aux_sym_5952 i (Finset.mem_insert_of_mem hi)
      have h_step_33973 : mvpolyAlgHomDef_22 k m S j ∈ q := aux_sym_5952 j (Finset.mem_insert_self _ _)
      set I' := Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J') with hI'
      have hR : IsRegularLocalRing (A ⧸ I') :=
        ideal_alg_hom_of_localization_lem_3 k m S q A J' hJ'
      set y : A := algebraMap S A (mvpolyAlgHomDef_22 k m S j) with hy
      have h_step_35346 : Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S (insert j J'))
          = I' ⊔ Ideal.span {y} := by
        rw [hI', hy, ideal_eq_of_finset_lem_4, ideal_eq_of_finset_lem_4, Finset.coe_insert,
          Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
          Set.image_singleton]
        exact sup_comm _ _
      have h_step_26873 : Ideal.map (Ideal.Quotient.mk I') (Ideal.span {y})
          = Ideal.span {Ideal.Quotient.mk I' y} := by
        rw [Ideal.map_span, Set.image_singleton]
      have e := (Ideal.quotEquivOfEq h_step_26873.symm).trans
        (DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span {y}))
      have h_step_42218 : ringKrullDim
          (A ⧸ Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S (insert j J')))
          = ringKrullDim ((A ⧸ I') ⧸ Ideal.span {Ideal.Quotient.mk I' y}) := by
        rw [h_step_35346]
        exact (ringKrullDim_eq_of_ringEquiv e).symm
      have h_step_5203 : IsLocalRing.maximalIdeal (A ⧸ I')
          = Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A) :=
        (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I')
          Ideal.Quotient.mk_surjective).symm
      have hy1 : Ideal.Quotient.mk I' y ∈ IsLocalRing.maximalIdeal (A ⧸ I') := by
        rw [h_step_5203, hy]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q (mvpolyAlgHomDef_22 k m S j)
            inferInstance).mpr h_step_33973)
      have hy2 : Ideal.Quotient.mk I' y ∉ IsLocalRing.maximalIdeal (A ⧸ I') ^ 2 := by
        rw [h_step_5203, ← Ideal.map_pow]
        intro hcon
        have h_step_34150 : y ∈ Ideal.comap (Ideal.Quotient.mk I')
            (Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A ^ 2)) := hcon
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h_step_34150
        rw [hy, hI'] at h_step_34150
        exact ideal_local_ring_of_localization_lem k m S q A J' hJ' j h_step_7750 h_step_34150
      have aux_sym_5024 :=
        IsRegularLocalRing.ideal_eq_of_local_ring_lem_2 hy1 hy2
      rw [h_step_42218, Finset.card_insert_of_notMem h_step_7750]
      have hcard : (((J'.card + 1 : ℕ)) : WithBot ℕ∞) = 1 + (J'.card : WithBot ℕ∞) := by
        push_cast
        ring
      rw [hcard, ← add_assoc, aux_sym_5024]
      exact ih hJ'

private theorem aux_lem_5915 (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] :
    ∃ (n : ℕ) (z : Fin n → Q), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal Q ∧
      (n : WithBot ℕ∞) = ringKrullDim Q := by
  classical
  have : IsLocalRing Q := inferInstance
  have : IsNoetherianRing Q := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) :=
    inferInstance
  have h_step_22017 : Function.Surjective (algebraMap Q (IsLocalRing.ResidueField Q)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, rfl⟩
  set b := Module.finBasis (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) with hb
  have hsurj : Function.Surjective (IsLocalRing.maximalIdeal Q).toCotangent :=
    Ideal.toCotangent_surjective _
  choose w hw using fun i => hsurj (b i)
  have h_step_18499 : Submodule.span Q (Set.range b) = ⊤ := by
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
      obtain ⟨c', rfl⟩ := h_step_22017 c
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hy
  have h_step_5657 : ⇑(IsLocalRing.maximalIdeal Q).toCotangent '' (Set.range w) = Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hw)
  have h_step_1084 : Submodule.span Q (Set.range w) = ⊤ := by
    refine IsLocalRing.CotangentSpace.map_eq_top_iff.mp ?_
    rw [Submodule.map_span, h_step_5657]
    exact h_step_18499
  refine ⟨Module.finrank (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q),
    fun i => ((w i : Q)), ?_, ?_⟩
  · have h1 : Submodule.map (IsLocalRing.maximalIdeal Q).subtype
        (Submodule.span Q (Set.range w)) = Ideal.span (Set.range fun i => ((w i : Q))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, h_step_1084, Submodule.map_subtype_top]
  · exact (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp ‹_›

theorem ideal_local_ring_eq_of_localization_lem_2 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S]
    [Algebra.Etale (mvpolyDef_194 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, mvpolyAlgHomDef_22 k m S j ∈ q) :
    ∃ (d : ℕ) (x : Fin d → S),
      (∀ i, x i ∈ q) ∧
      (∀ j ∈ J₀, ∃ i, x i = mvpolyAlgHomDef_22 k m S j) ∧
      Ideal.span (Set.range fun i => algebraMap S A (x i)) = IsLocalRing.maximalIdeal A ∧
      (d : WithBot ℕ∞) = ringKrullDim A := by
  classical
  set I := Ideal.map (algebraMap S A) (idealFinsetDef_3 k m S J₀) with h_step_23368
  have hreg : IsRegularLocalRing (A ⧸ I) :=
    ideal_alg_hom_of_localization_lem_3 k m S q A J₀ hJ₀
  have : IsLocalRing (A ⧸ I) := inferInstance
  obtain ⟨n, z, h_step_53158, h_step_39863⟩ := aux_lem_5915 (A ⧸ I)
  have h_step_29674 : I ≤ IsLocalRing.maximalIdeal A := by
    rw [h_step_23368]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro s hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q s inferInstance).mpr
      (le_of_ideal_finset_lem_5 k m S J₀ q hJ₀ hs)
  have h_step_3330 : IsLocalRing.maximalIdeal (A ⧸ I)
      = Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).symm
  choose a ha using fun i : Fin n => Ideal.Quotient.mk_surjective (z i)
  have h_step_36365 : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine (Ideal.mem_quotient_iff_mem h_step_29674).mp ?_
    rw [← h_step_3330, ha i, ← h_step_53158]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose aux_sym_638 aux_sym_1417 using fun i : Fin n => IsLocalization.surj (M := q.primeCompl) (a i)
  have hsq : ∀ i : Fin n, (aux_sym_638 i).1 ∈ q := by
    intro i
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (aux_sym_638 i).1 inferInstance).mp ?_
    rw [← aux_sym_1417 i]
    exact Ideal.mul_mem_right _ _ (h_step_36365 i)
  refine ⟨J₀.card + n,
    Fin.append
      (fun i : Fin J₀.card => mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
      (fun i : Fin n => (aux_sym_638 i).1), ?_, ?_, ?_, ?_⟩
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
            mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (aux_sym_638 i).1) i ∈ q := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hJ₀ _ (J₀.equivFin.symm i).2
      · rw [Fin.append_right]
        exact hsq i
    have h_step_24761 : Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (aux_sym_638 i).1) i)) ≤ IsLocalRing.maximalIdeal A := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _ inferInstance).mpr (hxq i)
    have h_step_8570 : I ≤ Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (aux_sym_638 i).1) i)) := by
      rw [h_step_23368, ideal_eq_of_finset_lem_4, Ideal.map_span, Set.image_image]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd n (J₀.equivFin ⟨j, Finset.mem_coe.mp hj⟩), ?_⟩
      refine congrArg (algebraMap S A) ?_
      rw [Fin.append_left, Equiv.symm_apply_apply]
    refine le_antisymm h_step_24761 ?_
    intro y hy
    refine (Ideal.mem_quotient_iff_mem h_step_8570).mp ?_
    have hz : ∀ i : Fin n, z i ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (aux_sym_638 i).1) i))) := by
      intro i
      have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S A ((aux_sym_638 i).2 : S))) :=
        (IsLocalization.map_units A ((aux_sym_638 i).2)).map (Ideal.Quotient.mk I)
      obtain ⟨v, aux_sym_6589⟩ := isUnit_iff_exists_inv.mp hunit
      have hmem : Ideal.Quotient.mk I (algebraMap S A ((aux_sym_638 i).1))
          ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
            algebraMap S A (Fin.append
              (fun i : Fin J₀.card =>
                mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
              (fun i : Fin n => (aux_sym_638 i).1) i))) := by
        refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.natAdd J₀.card i, ?_⟩)
        exact congrArg (algebraMap S A) (Fin.append_right _ _ i)
      have heq : Ideal.Quotient.mk I (algebraMap S A ((aux_sym_638 i).1))
          = z i * Ideal.Quotient.mk I (algebraMap S A ((aux_sym_638 i).2 : S)) := by
        rw [← aux_sym_1417 i, map_mul, ha i]
      have hzi : z i = Ideal.Quotient.mk I (algebraMap S A ((aux_sym_638 i).1)) * v := by
        rw [heq, mul_assoc, aux_sym_6589, mul_one]
      rw [hzi]
      exact Ideal.mul_mem_right _ _ hmem
    have aux_sym_1714 : IsLocalRing.maximalIdeal (A ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span (Set.range fun i =>
          algebraMap S A (Fin.append
            (fun i : Fin J₀.card =>
              mvpolyAlgHomDef_22 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
            (fun i : Fin n => (aux_sym_638 i).1) i))) := by
      rw [← h_step_53158]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hz i
    refine aux_sym_1714 ?_
    rw [h_step_3330]
    exact Ideal.mem_map_of_mem _ hy
  · have h2 := ideal_alg_hom_eq_of_localization_lem_4 k m S q A J₀ hJ₀
    rw [← h_step_23368] at h2
    rw [← h2, ← h_step_39863, Nat.cast_add]
    exact add_comm _ _

end AuxNs6572
