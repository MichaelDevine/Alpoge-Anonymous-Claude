import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs926

open CategoryTheory Limits AlgebraicGeometry TensorProduct

lemma schemes_curves_prop_lem_712 {F K Ω : Type} [Field F] [Field K] [Algebra F K] [Field Ω] [Algebra F Ω]
    [IsDomain (Ω ⊗[F] K)] (A : Subalgebra F K) : IsDomain (A ⊗[F] Ω) := by
  have hinj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id F Ω)) :=
    TensorProduct.map_injective_of_flat_flat (R := F) A.val.toLinearMap
      (LinearMap.id : Ω →ₗ[F] Ω) Subtype.val_injective Function.injective_id
  let f : A ⊗[F] Ω →ₐ[F] Ω ⊗[F] K :=
    (Algebra.TensorProduct.comm F K Ω).toAlgHom.comp
      (Algebra.TensorProduct.map A.val (AlgHom.id F Ω))
  exact Function.Injective.isDomain f ((Algebra.TensorProduct.comm F K Ω).injective.comp hinj)

lemma schemes_curves_prop_lem_1554 (F : Type) [Field F] : Subsingleton (Spec (.of F)) :=
  ⟨fun p q => PrimeSpectrum.ext (by
    have := p.isPrime
    have := q.isPrime
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal])⟩

lemma schemes_curves_prop_of_scheme_lem_622 {F Ω A : Type} [Field F] [Field Ω] [Algebra F Ω] [CommRing A]
    [Algebra F A] [IsDomain (A ⊗[F] Ω)] {X Z : Scheme.{0}} (t : X ⟶ Spec (.of F))
    (c : Spec (.of A) ⟶ X) (hc : c ≫ t = Spec.map (CommRingCat.ofHom (algebraMap F A)))
    (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of Ω))
    (h : IsPullback fst snd t (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))) :
    IsIntegral (pullback fst c) := by
  have h2 : IsPullback (pullback.snd fst c) (pullback.fst fst c ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap F A)))
      (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) := by
    rw [← hc]
    exact (IsPullback.paste_horiz (IsPullback.of_hasPullback fst c) h.flip).flip
  let e := h2.isoPullback ≪≫ pullbackSpecIso F A Ω
  have : Nonempty ↥(pullback fst c) := ⟨e.inv (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.hom

lemma schemes_curves_prop_of_scheme_lem_190 {Z U V : Scheme.{0}} (f : U ⟶ Z) (g : V ⟶ Z) [IsOpenImmersion f]
    [IsOpenImmersion g] [IsIntegral U] [IsIntegral V]
    (hcov : Set.range f ∪ Set.range g = Set.univ) (h_step_hyp_35970 : (Set.range f ∩ Set.range g).Nonempty) :
    IsIntegral Z := by
  have hst : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := by
    intro z
    have hz : z ∈ Set.range f ∪ Set.range g := hcov ▸ Set.mem_univ z
    rcases hz with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact isReduced_of_injective (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv
        (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv
        (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv.injective
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  have complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ {W : Scheme.{0}} (k : W ⟶ Z) [IsIntegral W], IsIrreducible (Set.range k) := by
    intro W k _
    rw [← Set.image_univ]
    exact (irreducibleSpace_def W |>.1 inferInstance).image k k.continuous.continuousOn
  have hsub : Set.range g ⊆ _root_.closure (Set.range f) := by
    intro x hx
    rw [mem_closure_iff]
    intro N hN h_step_hyp_16150
    obtain ⟨w, hw⟩ := (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 g).2 N (Set.range f) hN f.isOpenEmbedding.isOpen_range ⟨x, hx, h_step_hyp_16150⟩
      ⟨h_step_hyp_35970.some, h_step_hyp_35970.some_mem.2, h_step_hyp_35970.some_mem.1⟩
    exact ⟨w, hw.2⟩
  have huniv : _root_.closure (Set.range f) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hcov]
    exact Set.union_subset subset_closure hsub
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    have := isIrreducible_iff_closure.2 (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 f)
    rw [huniv] at this
    exact this
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end SchemesCurvesNs926

open CategoryTheory Limits AlgebraicGeometry TensorProduct in
theorem schemes_curves_eq_lem_1982 : IsCoreArithmeticEqPred204 := by
  intro polynomial_rings_eq_lem_2166 F K _ _ _ _ φ G hK _
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro Ω _ _ Z fst snd h
  have : IsDomain (Ω ⊗[F] K) := polynomial_rings_eq_lem_2166 F K hK.1 hK Ω
  have := SchemesCurvesNs926.schemes_curves_prop_lem_712 (Ω := Ω) (convex_measure_eq_lem_122 F φ)
  have := SchemesCurvesNs926.schemes_curves_prop_lem_712 (Ω := Ω) (convex_measure_eq_lem_122 F φ⁻¹)
  have := G.val_fld_5124
  have := G.val_fld_4572
  have := SchemesCurvesNs926.schemes_curves_prop_of_scheme_lem_622 G.t G.a G.abs_le_lem_908 fst snd h
  have := SchemesCurvesNs926.schemes_curves_prop_of_scheme_lem_622 G.t G.b G.prop_fld_1838 fst snd h
  have := SchemesCurvesNs926.schemes_curves_prop_lem_1554 F
  have hy : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) :=
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have hfst : Surjective fst := MorphismProperty.of_isPullback h.flip hy
  refine SchemesCurvesNs926.schemes_curves_prop_of_scheme_lem_190 (pullback.fst fst G.a) (pullback.fst fst G.b) ?_ ?_
  · rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, ← Set.preimage_union, G.cover,
      Set.preimage_univ]
  · obtain ⟨p⟩ : Nonempty (Spec (.of ↥(convex_measure_eq_lem_122 F φ ⊔ convex_measure_eq_lem_122 F φ⁻¹))) := inferInstance
    obtain ⟨z, hz⟩ := hfst.surj (G.a (spec (Subalgebra.inclusion
      (le_sup_left (b := convex_measure_eq_lem_122 F φ⁻¹))).toRingHom p))
    refine ⟨z, ?_, ?_⟩
    · rw [Scheme.Pullback.range_fst]
      exact ⟨_, hz.symm⟩
    · rw [Scheme.Pullback.range_fst]
      refine ⟨spec (Subalgebra.inclusion (le_sup_right (a := convex_measure_eq_lem_122 F φ))).toRingHom p, ?_⟩
      rw [hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.meet.w]

end Arithmetic2.SmoothCurve
