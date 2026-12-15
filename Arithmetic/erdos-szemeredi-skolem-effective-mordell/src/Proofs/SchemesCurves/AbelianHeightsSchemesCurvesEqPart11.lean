module
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurves540

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Order

private lemma schemes_curves_eq_lem_3058 (F R : Type) [Field F] [CommRing R] [IsDomain R]
    [Algebra F R] [Algebra.FiniteType F R] :
    ∃ n : ℕ, ringKrullDim R = n ∧ Algebra.trdeg F R = n := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg F R
  let _ : Algebra (MvPolynomial (Fin s) F) R := g.toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial (Fin s) F) R :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) F) R := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) F) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hdim : ringKrullDim (MvPolynomial (Fin s) F) = s := by
    simp [ringKrullDim_eq_zero_of_field]
  refine ⟨s, le_antisymm ?_ ?_, ?_⟩
  · rw [← hdim]
    exact krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) F) R))
      fun P Q h => Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin s) F) h
  · obtain ⟨l, hl⟩ := (le_krullDim_iff (n := s)).1 (le_of_eq hdim.symm)
    obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (R := MvPolynomial (Fin s) F) (S := R) l.head.asIdeal ⊥ (by
        rw [Ideal.under_bot]
        · exact bot_le)
    have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hl, ← hL]
    exact L.length_le_krullDim
  · have h1 : Algebra.trdeg F (MvPolynomial (Fin s) F) = s := by
      simp [MvPolynomial.trdeg_of_isDomain]
    have h2 : Algebra.trdeg (MvPolynomial (Fin s) F) R = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq F (MvPolynomial (Fin s) F) (A := R), h1, h2, add_zero]

private lemma schemes_curves_eq_of_scheme_lem_394 (Y : Scheme) :
    topologicalKrullDim Y = krullDim Y := by
  let _ : PartialOrder Y := specializationOrder Y
  exact krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))

private lemma schemes_curves_le_of_scheme_lem_82 {Y : Scheme} (U : Y.affineOpens) :
    ringKrullDim Γ(Y, U) ≤ topologicalKrullDim Y := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, U)]
  change topologicalKrullDim (Spec Γ(Y, U)) ≤ _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
  exact topologicalKrullDim_subspace_le Y U

private lemma schemes_curves_le_of_scheme_lem_48 {Y : Scheme} (U : Y.affineOpens) (x : Y)
    (hx : x ∈ (U : Y.Opens)) : (coheight x : WithBot ℕ∞) ≤ ringKrullDim Γ(Y, U) := by
  have h := coheight_eq_of_isOpenImmersion (U : Y.Opens).ι (x := (⟨x, hx⟩ : (U : Y.Opens)))
  have hx' : (U : Y.Opens).ι ⟨x, hx⟩ = x := rfl
  rw [hx'] at h
  rw [h, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, U)]
  change _ ≤ topologicalKrullDim (Spec Γ(Y, U))
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph,
    schemes_curves_eq_of_scheme_lem_394]
  exact coheight_le_krullDim _

namespace AbelianVariety

variable {F : Type} [Field F]

private lemma schemes_curves_prop_lem_998 (A : AbelianVariety F) (U : A.toOver.left.Opens)
    (hU : IsAffineOpen U) :
    letI := A.schemesCurvesDef_540 U
    Algebra.FiniteType F Γ(A.toOver.left, U) := by
  have h := A.toOver.hom.finiteType_appLE (isAffineOpen_top _) hU le_top
  have hs : (Scheme.ΓSpecIso (.of F)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv.surjective
  exact h.comp hs

private lemma schemes_curves_prop_lem_1158 (A : AbelianVariety F) (U : A.toOver.left.Opens)
    [Nonempty U] :
    letI := A.schemesCurvesDef_540 U
    IsScalarTower F Γ(A.toOver.left, U) A.SchemesCurvesStruct8 := by
  let _ := A.schemesCurvesDef_540 U
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
      A.toOver.left.germToFunctionField ⊤).hom =
    (A.toOver.left.germToFunctionField U).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      A.toOver.hom.appTop ≫ A.toOver.left.presheaf.map (homOfLE le_top).op).hom
  rw [← CommRingCat.hom_comp, Category.assoc, Category.assoc, TopCat.Presheaf.germ_res]

private lemma schemes_curves_eq_lem_1766 (A : AbelianVariety F) (U : A.toOver.left.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    ∃ n : ℕ, ringKrullDim Γ(A.toOver.left, U) = n ∧ Algebra.trdeg F A.SchemesCurvesStruct8 = n := by
  let _ := A.schemesCurvesDef_540 U
  have := A.schemes_curves_prop_lem_998 U hU
  have := A.schemes_curves_prop_lem_1158 U
  have := functionField_isFractionRing_of_isAffineOpen A.toOver.left U hU
  have : FaithfulSMul F Γ(A.toOver.left, U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul Γ(A.toOver.left, U) A.SchemesCurvesStruct8 :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (A.toOver.left.germToFunctionField_injective U)
  have : Algebra.IsAlgebraic Γ(A.toOver.left, U) A.SchemesCurvesStruct8 :=
    IsLocalization.isAlgebraic A.SchemesCurvesStruct8 (nonZeroDivisors Γ(A.toOver.left, U))
  obtain ⟨n, h1, h2⟩ := schemes_curves_eq_lem_3058 F Γ(A.toOver.left, U)
  refine ⟨n, h1, ?_⟩
  have h3 : Algebra.trdeg Γ(A.toOver.left, U) A.SchemesCurvesStruct8 = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq F Γ(A.toOver.left, U) (A := A.SchemesCurvesStruct8), h3, add_zero, h2]

private lemma schemes_curves_eq_lem_1510 (A : AbelianVariety F) :
    ∃ n : ℕ, topologicalKrullDim A.toOver.left = n ∧ Algebra.trdeg F A.SchemesCurvesStruct8 = n := by
  have hcover (y : A.toOver.left) :
      ∃ V : A.toOver.left.affineOpens, y ∈ (V : A.toOver.left.Opens) := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      A.toOver.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨⟨V, hV⟩, hyV⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty A.toOver.left)
  obtain ⟨W, hxW⟩ := hcover x
  have : Nonempty (W : A.toOver.left.Opens) := ⟨⟨x, hxW⟩⟩
  obtain ⟨n, hn, matrix_linear_mem_lem_1702⟩ := A.schemes_curves_eq_lem_1766 W W.2
  refine ⟨n, le_antisymm ?_ (hn ▸ schemes_curves_le_of_scheme_lem_82 W), matrix_linear_mem_lem_1702⟩
  rw [schemes_curves_eq_of_scheme_lem_394, krullDim_eq_iSup_coheight]
  refine iSup_le fun y => ?_
  obtain ⟨V, hyV⟩ := hcover y
  have : Nonempty (V : A.toOver.left.Opens) := ⟨⟨y, hyV⟩⟩
  obtain ⟨m, hm, h_step_hyp_2966⟩ := A.schemes_curves_eq_lem_1766 V V.2
  have hmn : m = n := by exact_mod_cast h_step_hyp_2966.symm.trans matrix_linear_mem_lem_1702
  exact (schemes_curves_le_of_scheme_lem_48 V y hyV).trans (by rw [hm, hmn])

end AbelianVariety

theorem schemes_curves_eq_lem_3504 : SchemesCurvesStruct60 := by
  intro F _ A
  obtain ⟨n, hdim, matrix_linear_mem_lem_1702⟩ := A.schemes_curves_eq_lem_1510
  have : A.dim = n := by
    simp [AbelianVariety.dim, hdim]
  rw [matrix_linear_mem_lem_1702, this]

end Arithmetic2.AbelianHeights
