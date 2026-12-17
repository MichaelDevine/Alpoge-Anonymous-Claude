module
public import Proofs.Scheme.SchemeMatrixDet

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Order

private lemma aux_eq_lem_12493 (F R : Type) [Field F] [CommRing R] [IsDomain R]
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

private lemma eq_of_scheme_lem_185 (Y : Scheme) :
    topologicalKrullDim Y = krullDim Y := by
  let _ : PartialOrder Y := specializationOrder Y
  exact krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))

private lemma le_of_scheme_lem_55 {Y : Scheme} (U : Y.affineOpens) :
    ringKrullDim Γ(Y, U) ≤ topologicalKrullDim Y := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, U)]
  change topologicalKrullDim (Spec Γ(Y, U)) ≤ _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
  exact topologicalKrullDim_subspace_le Y U

private lemma le_of_scheme_lem_32 {Y : Scheme} (U : Y.affineOpens) (x : Y)
    (hx : x ∈ (U : Y.Opens)) : (coheight x : WithBot ℕ∞) ≤ ringKrullDim Γ(Y, U) := by
  have h := coheight_eq_of_isOpenImmersion (U : Y.Opens).ι (x := (⟨x, hx⟩ : (U : Y.Opens)))
  have hx' : (U : Y.Opens).ι ⟨x, hx⟩ = x := rfl
  rw [hx'] at h
  rw [h, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, U)]
  change _ ≤ topologicalKrullDim (Spec Γ(Y, U))
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph,
    eq_of_scheme_lem_185]
  exact coheight_le_krullDim _

namespace AuxNs6036

variable {F : Type} [Field F]

private lemma aux_lem_20353 (A : AuxNs6036 F) (U : A.toOver.left.Opens)
    (hU : IsAffineOpen U) :
    letI := A.schemeDef_172 U
    Algebra.FiniteType F Γ(A.toOver.left, U) := by
  have h := A.toOver.hom.finiteType_appLE (isAffineOpen_top _) hU le_top
  have hs : (Scheme.ΓSpecIso (.of F)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv.surjective
  exact h.comp hs

private lemma aux_lem_23479 (A : AuxNs6036 F) (U : A.toOver.left.Opens)
    [Nonempty U] :
    letI := A.schemeDef_172 U
    IsScalarTower F Γ(A.toOver.left, U) A.auxDef_212 := by
  let _ := A.schemeDef_172 U
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
      A.toOver.left.germToFunctionField ⊤).hom =
    (A.toOver.left.germToFunctionField U).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      A.toOver.hom.appTop ≫ A.toOver.left.presheaf.map (homOfLE le_top).op).hom
  rw [← CommRingCat.hom_comp, Category.assoc, Category.assoc, TopCat.Presheaf.germ_res]

private lemma aux_eq_lem_7107 (A : AuxNs6036 F) (U : A.toOver.left.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    ∃ n : ℕ, ringKrullDim Γ(A.toOver.left, U) = n ∧ Algebra.trdeg F A.auxDef_212 = n := by
  let _ := A.schemeDef_172 U
  have := A.aux_lem_20353 U hU
  have := A.aux_lem_23479 U
  have := functionField_isFractionRing_of_isAffineOpen A.toOver.left U hU
  have : FaithfulSMul F Γ(A.toOver.left, U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul Γ(A.toOver.left, U) A.auxDef_212 :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (A.toOver.left.germToFunctionField_injective U)
  have : Algebra.IsAlgebraic Γ(A.toOver.left, U) A.auxDef_212 :=
    IsLocalization.isAlgebraic A.auxDef_212 (nonZeroDivisors Γ(A.toOver.left, U))
  obtain ⟨n, h1, h2⟩ := aux_eq_lem_12493 F Γ(A.toOver.left, U)
  refine ⟨n, h1, ?_⟩
  have h3 : Algebra.trdeg Γ(A.toOver.left, U) A.auxDef_212 = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq F Γ(A.toOver.left, U) (A := A.auxDef_212), h3, add_zero, h2]

private lemma aux_eq_lem_6165 (A : AuxNs6036 F) :
    ∃ n : ℕ, topologicalKrullDim A.toOver.left = n ∧ Algebra.trdeg F A.auxDef_212 = n := by
  have hcover (y : A.toOver.left) :
      ∃ V : A.toOver.left.affineOpens, y ∈ (V : A.toOver.left.Opens) := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      A.toOver.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨⟨V, hV⟩, hyV⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty A.toOver.left)
  obtain ⟨W, hxW⟩ := hcover x
  have : Nonempty (W : A.toOver.left.Opens) := ⟨⟨x, hxW⟩⟩
  obtain ⟨n, hn, aux_sym_6778⟩ := A.aux_eq_lem_7107 W W.2
  refine ⟨n, le_antisymm ?_ (hn ▸ le_of_scheme_lem_55 W), aux_sym_6778⟩
  rw [eq_of_scheme_lem_185, krullDim_eq_iSup_coheight]
  refine iSup_le fun y => ?_
  obtain ⟨V, hyV⟩ := hcover y
  have : Nonempty (V : A.toOver.left.Opens) := ⟨⟨y, hyV⟩⟩
  obtain ⟨m, hm, h_step_2570⟩ := A.aux_eq_lem_7107 V V.2
  have hmn : m = n := by exact_mod_cast h_step_2570.symm.trans aux_sym_6778
  exact (le_of_scheme_lem_32 V y hyV).trans (by rw [hm, hmn])

end AuxNs6036

theorem aux_lem_28800 : auxDef_3058 := by
  intro F _ A
  obtain ⟨n, hdim, aux_sym_6778⟩ := A.aux_eq_lem_6165
  have : A.dim = n := by
    simp [AuxNs6036.dim, hdim]
  rw [aux_sym_6778, this]

end aux_sym_5167.aux_sym_6953
