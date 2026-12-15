import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs632

open CategoryTheory AlgebraicGeometry

theorem scheme_exists_lem_4 {R : Type} [CommRing R] {X : Scheme.{0}} (t : X ⟶ Spec (.of R))
    [SmoothOfRelativeDimension 1 t] (x : X) :
    ∃ (W : X.Opens) (_ : IsAffineOpen W) (_ : x ∈ W) (e : W ≤ t ⁻¹ᵁ ⊤),
      RingHom.IsStandardSmoothOfRelativeDimension 1
        ((t.appLE ⊤ W e).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := t) x
  obtain ⟨r, s, hxs, e', hP⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway 1).right
    (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves 1).away
    x ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ ⟨V, hV⟩ ⟨V, hV⟩ hx hx e hf trivial
  refine ⟨X.basicOpen s, hV.basicOpen s, hxs, fun _ _ ↦ trivial, ?_⟩
  have heq : t.appLE ⊤ (X.basicOpen s) (fun _ _ ↦ trivial) =
      (Spec (.of R)).presheaf.map (homOfLE ((Spec (.of R)).basicOpen_le r)).op ≫
        t.appLE ((Spec (.of R)).basicOpen r) (X.basicOpen s) e' := by
    rw [Scheme.Hom.map_appLE]
  have : IsLocalization.Away r Γ(Spec (.of R), (Spec (.of R)).basicOpen r) :=
    (isAffineOpen_top _).isLocalization_basicOpen r
  have h0 := RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Γ(Spec (.of R), (Spec (.of R)).basicOpen r)) r
  have hi := RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  rw [heq, CommRingCat.hom_comp]
  have := (hP.comp h0).comp hi
  exact this

theorem artin_galois_eq_lem_7100 {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K)
    (he : ∀ a, e (constants_2 t a) = algebraMap R K a) (x : X) :
    ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
      IsAffineOpen U ∧ (B : Set K) = e '' submoduleDef_2 U ∧ IsChart B z := by
  obtain ⟨W, hW, hxW, h_step_hyp_40694, hφ⟩ := scheme_exists_lem_4 t x
  obtain ⟨g, h_poly_hyp_80, hg⟩ := hφ.exists_etale_mvPolynomial
  have hgen : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hxW⟩
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  set φ := (t.appLE ⊤ W h_step_hyp_40694).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom with h_step_hyp_7710
  let ψ : Γ(X, W) →+* K := e.toRingHom.comp (X.presheaf.germ W _ hgen).hom
  have hψ : Function.Injective ψ := e.injective.comp (germ_injective_of_isIntegral X _ hgen)
  have hψφ : ∀ a, ψ (φ a) = algebraMap R K a := by
    intro a
    rw [← he a]
    simp only [ψ, φ, constants_2, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply]
    rfl
  let _ : Algebra R Γ(X, W) := φ.toAlgebra
  let norm_le_fld_4 : Γ(X, W) →ₐ[R] K := { ψ with commutes' := hψφ }
  let B := norm_le_fld_4.range
  have hB : (B : Set K) = e '' submoduleDef_2 W := by
    ext f
    simp only [B, AlgHom.coe_range, Set.mem_range, Set.mem_image, submoduleDef_2]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨hgen, a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨h, a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  let ι : Γ(X, W) ≃ₐ[R] B := AlgEquiv.ofInjective norm_le_fld_4 hψ
  refine ⟨W, B, ψ (g (MvPolynomial.X 0)), hxW, hW, hB, ?_, ⟨g (MvPolynomial.X 0), rfl⟩, ?_⟩
  · have hfr := functionField_isFractionRing_of_isAffineOpen X W hW
    have : FaithfulSMul B K :=
      (faithfulSMul_iff_algebraMap_injective B K).mpr Subtype.val_injective
    refine IsFractionRing.of_field (R := B) (K := K) fun k ↦ ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, W)) (e.symm k)
    refine ⟨⟨ψ a, a, rfl⟩, ⟨ψ b, b, rfl⟩, ?_⟩
    show k = e (X.presheaf.germ W _ hgen a) / e (X.presheaf.germ W _ hgen b)
    rw [← map_div₀]
    change _ = e (algebraMap Γ(X, W) X.functionField a / algebraMap Γ(X, W) X.functionField b)
    rw [hab, RingEquiv.apply_symm_apply]
  · let eqv : Polynomial R ≃ₐ[R] MvPolynomial (Fin 1) R :=
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm
    let z : B := ⟨ψ (g (MvPolynomial.X 0)), g (MvPolynomial.X 0), rfl⟩
    have key : (Polynomial.aeval z).toRingHom = ι.toRingHom.comp (g.comp eqv.toRingHom) := by
      apply Polynomial.ringHom_ext
      · intro a
        apply Subtype.ext
        have h1 : g (MvPolynomial.C a) = φ a := congrArg (fun f ↦ f a) h_poly_hyp_80
        simp only [eqv, ι, norm_le_fld_4] at *
        simp [h1]
        exact (hψφ a).symm
      · apply Subtype.ext
        simp [eqv, ι, norm_le_fld_4]
        rfl
    rw [key]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective eqv.bijective) hg)
      (RingHom.Etale.of_bijective ι.bijective)

end SchemesCurvesNs632

theorem schemes_curves_eq_lem_862 : SchemesCurvesNs632 := by
  intro R K _ _ _ X _ t _ e he x
  exact SchemesCurvesNs632.artin_galois_eq_lem_7100 t e he x

end Arithmetic2.SmoothCurve
