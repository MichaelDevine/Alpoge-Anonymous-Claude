module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev auxDef_6737 (i : Fin 2) : Type :=
  Away aux_sym_8591 (X i : MvPolynomial (Fin 2) ℚ)

private abbrev mvpolyLocalizationSubmonoidDef (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev auxDef_3634 (i : Fin 2) : ℚ →+* auxDef_6737 i :=
  (algebraMap (aux_sym_8591 0) (auxDef_6737 i)).comp (algebraMap ℚ (aux_sym_8591 0))

private noncomputable def aux_sym_8349 (i j : Fin 2) : auxDef_6737 i :=
  Away.mk aux_sym_8591 (aux_sym_3373 i) 1 (X j) (by simpa using aux_sym_3373 j)

private noncomputable def auxDef_8968 (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* auxDef_6737 i :=
  eval₂Hom (auxDef_3634 i) fun _ ↦ aux_sym_8349 i j

private noncomputable def mvpolyDef_248 (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def mvpolyLocalizationRingHomDef_13 (i : Fin 2) :
    mvpolyLocalizationSubmonoidDef i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := mvpolyDef_248 i) (by simp [mvpolyDef_248])

private lemma alg_hom_eq_of_mvpoly_lem_10 (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    mvpolyLocalizationRingHomDef_13 i (algebraMap _ (mvpolyLocalizationSubmonoidDef i) a) = mvpolyDef_248 i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma mvpoly_alg_hom_eq_lem_4 (i : Fin 2) (c : ℚ) :
    (auxDef_3634 i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (mvpolyLocalizationSubmonoidDef i) (C c) := by
  rfl

private lemma mvpoly_alg_hom_lem_22 (i j : Fin 2) :
    (aux_sym_8349 i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (mvpolyLocalizationSubmonoidDef i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (mvpolyLocalizationSubmonoidDef i) (X j) := by
  rw [aux_sym_8349, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (mvpolyLocalizationSubmonoidDef i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma aux_lem_30946 {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma aux_eq_lem_8809 {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma ring_hom_alg_hom_lem_7 {i j : Fin 2} (hij : j ≠ i) :
    ((mvpolyLocalizationRingHomDef_13 i).comp (algebraMap (auxDef_6737 i) (mvpolyLocalizationSubmonoidDef i))).comp (auxDef_8968 i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((mvpolyLocalizationRingHomDef_13 i).comp (algebraMap _ _)).comp (auxDef_8968 i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(mvpolyLocalizationRingHomDef_13 i $(mvpoly_alg_hom_lem_22 i j))
    rw [map_mul, alg_hom_eq_of_mvpoly_lem_10, alg_hom_eq_of_mvpoly_lem_10] at h
    simpa [auxDef_8968, mvpolyDef_248, hij] using h

private lemma aux_surjective_lem_37 {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (auxDef_8968 i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective aux_sym_8591 (aux_sym_3373 i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (mvpolyLocalizationSubmonoidDef i) (X i ^ n)) :=
    IsLocalization.map_units (mvpolyLocalizationSubmonoidDef i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have aux_sym_1068 : (Away.mk aux_sym_8591 (aux_sym_3373 i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (mvpolyLocalizationSubmonoidDef i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [aux_sym_1068, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have aux_sym_8921 : m i + m j = n := by
    refine aux_eq_lem_8809 hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [aux_lem_30946 hij, ← aux_sym_8921, pow_add]
  simp only [map_mul, map_pow, auxDef_8968, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, mvpoly_alg_hom_eq_lem_4]
  rw [← mvpoly_alg_hom_lem_22 i j]
  ring

private lemma aux_lem_23013 (i : Fin 2) :
    (auxDef_3634 i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (auxDef_3634 i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (auxDef_8968 i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (ring_hom_alg_hom_lem_7 hij) a
    have hb := RingHom.congr_fun (ring_hom_alg_hom_lem_7 hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] auxDef_6737 i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (auxDef_8968 i i.rev)
      ⟨hinj, aux_surjective_lem_37 hij⟩) fun c ↦ by
        change auxDef_8968 i i.rev (C c) = auxDef_3634 i c
        rw [auxDef_8968, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma i_sup_eq_lem_55 : ⨆ i, auxDef_10157 i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff aux_sym_8591 x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem aux_lem_31353 : auxDef_5112 := by
  unfold auxDef_5112 schemeAlgHomDef_15
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    i_sup_eq_lem_55]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec aux_sym_8591 (X i) (aux_sym_3373 i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (aux_lem_23013 i)

end aux_sym_5167.V.aux_sym_956
