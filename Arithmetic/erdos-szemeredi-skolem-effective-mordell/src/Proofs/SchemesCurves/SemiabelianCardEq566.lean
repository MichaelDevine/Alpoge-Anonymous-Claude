import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace SchemesCurvesNs870

variable {k : Type} [Field k] [Fintype k]

lemma card_eq_lem_566 (R : Type) [CommRing R] [Algebra k R] (m : ℕ) (a : R) :
    (FiniteField.frobeniusAlgHom k R ^ m) a = a ^ (Fintype.card k ^ m) := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma card_eq_lem_494 (K : Type) [Field K] [Algebra k K] {m : ℕ} (hm : 0 < m) (y : DualNumber K) :
    y ^ (Fintype.card k ^ m) = TrivSqZeroExt.inl (y.fst ^ (Fintype.card k ^ m)) := by
  have hq : ((Fintype.card k ^ m : ℕ) : K) = 0 := by
    rw [Nat.cast_pow, ← map_natCast (algebraMap k K), FiniteField.cast_card_eq_zero, map_zero,
      zero_pow hm.ne']
  ext
  · simp
  · rw [TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_inl, nsmul_eq_mul, hq, zero_mul]

omit [Fintype k] in
lemma schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (ψ : R →ₐ[k] S) (χ : S →ₐ[k] T) :
    specMap (χ.comp ψ) = specMap χ ≫ specMap ψ := by
  ext1
  simp only [specMap, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

end SchemesCurvesNs870

theorem schemes_curves_eq_lem_1048 : IsSchemesCurvesEqPred220 := by
  intro h_step_hyp_38252 hInj k _ _ B m x hm hx
  let X := B.toOver.left
  let K := B.SchemesCurvesStruct8
  let F : spec k K ⟶ B.toOver := convexMeasureDef_12 k K m ≫ x
  let ξ : spec k K ⟶ B.toOver := F * x⁻¹
  let pt : Spec (CommRingCat.of K) := default
  obtain ⟨U, hU, hpU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show ξ.left pt ∈ (⊤ : X.Opens) from trivial)
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hpU⟩⟩
  have hrange : Set.range ξ.left ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨y, rfl⟩
    rw [hU.range_fromSpec,
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))) y pt]
    exact hpU
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec ξ.left hrange)
  have hξ : Spec.map φ ≫ hU.fromSpec = ξ.left := by rw [hφ, IsOpenImmersion.lift_fac]
  have hgen : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hxU : x.left = Spec.map (X.germToFunctionField U) ≫ hU.fromSpec := by
    rw [hx, ← hU.fromSpecStalk_eq_fromSpecStalk hgen]
    rfl
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hU.fromSpec ≫ B.toOver.hom)
  let _ : Algebra k Γ(X, U) := ψ.hom.toAlgebra
  have h_finrank_hyp_4 : ψ ≫ X.germToFunctionField U = CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← Category.assoc, ← hxU, Over.w x]
    rfl
  have : IsScalarTower k Γ(X, U) K := IsScalarTower.of_algebraMap_eq' (by
    rw [← CommRingCat.hom_ofHom (algebraMap k K), ← h_finrank_hyp_4]
    rfl)
  have : IsFractionRing Γ(X, U) K := functionField_isFractionRing_of_isAffineOpen X U hU
  have h_eq_hyp_1516 : ψ ≫ φ = CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← Category.assoc, hξ, Over.w ξ]
    rfl
  let g : Γ(X, U) →ₐ[k] K :=
    { φ.hom with commutes' := fun c => congrArg (fun f => f.hom c) h_eq_hyp_1516 }
  have hft : LocallyOfFiniteType (Spec.map ψ) := by
    rw [hψ]
    infer_instance
  have : Algebra.FiniteType k Γ(X, U) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  have : Algebra.EssFiniteType Γ(X, U) K :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors Γ(X, U))
  have deriv_sum_eq_of_diff_lem_2 : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k Γ(X, U) K
  let E := IntermediateField.adjoin k (Set.range g)
  let inl : K →ₐ[k] DualNumber K := TrivSqZeroExt.inlAlgHom k K K
  have halg : Algebra.IsAlgebraic E K := by
    have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
    refine h_step_hyp_38252 E K this ?_
    intro s hs a
    let s' : K →ₐ[k] DualNumber K := s.restrictScalars k
    have hsg : ∀ r, s' (g r) = inl (g r) := fun r => by
      have hr : g r ∈ E := IntermediateField.subset_adjoin k _ ⟨r, rfl⟩
      exact s.commutes ⟨g r, hr⟩
    have hsF : s'.comp (FiniteField.frobeniusAlgHom k K ^ m) =
        inl.comp (FiniteField.frobeniusAlgHom k K ^ m) := by
      refine AlgHom.ext fun b => ?_
      simp only [AlgHom.comp_apply, SchemesCurvesNs870.card_eq_lem_566, map_pow]
      rw [SchemesCurvesNs870.card_eq_lem_494 K hm]
      simp [s', inl, hs]
    have hF : specMap s' ≫ F = specMap inl ≫ F := by
      simp only [F, convexMeasureDef_12, ← Category.assoc, ← SchemesCurvesNs870.schemes_curves_eq_lem_1962, hsF]
    have h_step_hyp_60028 : specMap s' ≫ ξ = specMap inl ≫ ξ := by
      ext1
      simp only [specMap, Over.comp_left, Over.homMk_left, ← hξ, ← Category.assoc, ← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun r => hsg r)
    have hx' : specMap s' ≫ x = specMap inl ≫ x := by
      simp only [ξ, MonObj.comp_mul, GrpObj.comp_inv, hF] at h_step_hyp_60028
      exact inv_injective (mul_left_cancel h_step_hyp_60028)
    have h_eq_hyp_6194 : (s' : K →+* DualNumber K) = (inl : K →+* DualNumber K) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(X, U))
      have h := congrArg Over.Hom.left hx'
      simp only [specMap, Over.comp_left, Over.homMk_left, hxU, ← Category.assoc,
        ← Spec.map_comp, cancel_mono] at h
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    have := congrArg (fun f => (f a).snd) h_eq_hyp_6194
    simpa [s', inl] using this
  have hginj : Injective g := hInj k Γ(X, U) K g deriv_sum_eq_of_diff_lem_2 halg
  refine ⟨IsFractionRing.liftAlgHom (K := K) hginj, ?_⟩
  have h_eq_hyp_3244 : specMap (IsFractionRing.liftAlgHom (K := K) hginj) ≫ x = ξ := by
    ext1
    simp only [specMap, Over.comp_left, Over.homMk_left, hxU, ← hξ, ← Category.assoc,
      ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    exact IsFractionRing.lift_algebraMap hginj r
  rw [h_eq_hyp_3244]
  exact (inv_mul_cancel_right F x).symm

end Arithmetic2.AbelianHeights.Semiabelian
