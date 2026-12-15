import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme242
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly920
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace SchemesCurvesNs936

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem schemes_curves_eq_of_scheme_lem_532 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ} (f : A ⟶ B)
    (g : B ⟶ C) (f' : A ⟶ D) (g' : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x) := by
  have h1 : (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map (f ≫ g)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x)
      = (Z.presheaf.map (f' ≫ g')).hom x := by
    rw [Functor.map_comp]; rfl
  have h3 : Z.presheaf.map (f ≫ g) = Z.presheaf.map (f' ≫ g') := by
    apply Scheme.schemes_curves_eq_of_scheme_lem_1036
  rw [h1, h2, h3]

private theorem schemes_curves_eq_of_scheme_lem_1030 {Z : Scheme.{u}} (V : Z.Opens) (x : Γ(Z, V)) :
    V.topIso.hom.hom (V.topIso.inv.hom x) = x :=
  V.topIso.commRingCatIsoToRingEquiv.right_inv x

private theorem schemes_curves_eq_of_scheme_lem_864 {Z : Scheme.{u}} (V : Z.Opens) :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  simp
  apply Scheme.schemes_curves_eq_of_scheme_lem_1036

private theorem schemes_curves_eq_lem_906 (f : Y ⟶ X) {U W : X.Opens} {V : Y.Opens} (hWU : W ≤ U)
    (e : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hVU = X.presheaf.map (homOfLE hWU).op ≫ f.appLE W V e := by
  rw [Scheme.Hom.map_appLE]

private theorem schemes_curves_prop_lem_1638 {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (e : A ≃+* B) (hf : f.Etale) : (f.comp e.toRingHom).Etale :=
  RingHom.Etale.respectsIso.2 f e hf

private def schemesCurvesDef_508 (m d : ℕ) :
    ULift.{u} (Fin (m + d)) ≃ ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

private theorem schemes_curves_eq_lem_414 (m d : ℕ) (j : Fin m) :
    schemesCurvesDef_508 m d (ULift.up (Fin.castAdd d j)) = Sum.inl (ULift.up j) := by
  simp [schemesCurvesDef_508]

private theorem schemes_curves_prop_lem_708 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (h1 : @Algebra.FormallyEtale A B _ _ f.toAlgebra)
    (h2 : @Algebra.FinitePresentation A B _ _ f.toAlgebra) : f.Etale :=
  @Algebra.Etale.mk A B _ _ f.toAlgebra h1 h2

private theorem schemes_curves_eq_of_ideal_lem_334 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : ∀ x, g (f x) = x) (I : Ideal A) (hI : Ideal.map f I = ⊤) : I = ⊤ := by
  have h2 : Ideal.map g (Ideal.map f I) = I := by
    rw [Ideal.map_map]
    have hc : g.comp f = RingHom.id A := RingHom.ext hgf
    rw [hc, Ideal.map_id]
  rw [hI, Ideal.map_top] at h2
  exact h2.symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_296 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    idealSchemeIdealDef_4 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [schemes_curves_eq_of_ideal_scheme_lem_962,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1,
    hD, Ideal.map_top]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_966 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : idealSchemeIdealDef_4 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, ← schemes_curves_eq_of_ideal_scheme_lem_962, hD]
    simp
  rw [schemes_curves_eq_of_scheme_lem_864] at h1
  exact schemes_curves_eq_of_ideal_lem_334 _ V.topIso.hom.hom (schemes_curves_eq_of_scheme_lem_1030 V) _ h1

private theorem SchemesCurvesStruct140 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {V : Y.Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ(Y, V) _ _ (schemesCurvesDef_540 k (h ≫ p) V) :=
  @SchemeStruct38 k _ Y (h ≫ p) _ ⟨V, hV⟩ (schemesCurvesDef_540 k (h ≫ p) V)
    (schemes_curves_eq_of_scheme_lem_832 k (h ≫ p) V)

private theorem mvpoly_poly_prop_of_scheme_lem_2 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} (coreArithmeticDef_1054 : SchemesCurvesNs632 p W m)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) {d : ℕ}
    (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme) (h_le_hyp_1368 : Etale g)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (m + d))) k →+* Γ(Y, V),
      ψ.Etale ∧ (∀ a : k, ψ (MvPolynomial.C a) = schemeDef_282 k (h ≫ p) V a) ∧
        ∀ j : Fin m, ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j)))
          = (h.appLE W V e).hom (coreArithmeticDef_1054.artinGaloisDef_50 j) := by
  have := h_le_hyp_1368
  let _ : Algebra k Γ(X, W) := schemesCurvesDef_540 k p W
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := coreArithmeticDef_1054.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := coreArithmeticDef_1054.mvpoly_poly_prop_lem
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    coreArithmeticDef_1054.mvpoly_poly_prop_lem_322 hW
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    mvpoly_poly_prop_of_scheme_lem_4 hW hV g
  set χ : MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k →+* Γ(Y, V) :=
    (mvpolyPolySchemeDef hW g).comp
      (SchemesCurvesNs228.mvpolyPolyDef_446 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)).toRingHom
    with h_step_hyp_9744
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) := χ.toAlgebra
  let _ := SchemesCurvesNs228.mvpolyPolyDef_1168 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
  have : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [SchemesCurvesNs228.mvpoly_poly_eq_lem_250]
      rfl)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) :=
    SchemesCurvesNs228.mvpoly_poly_prop_lem_346 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
      Γ(Y, V)
  have h_step_hyp_39564 : ∀ a : k, χ (MvPolynomial.C a) = schemeDef_282 k (h ≫ p) V a := by
    intro a
    have hc := (SchemesCurvesNs228.mvpolyPolyDef_446 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W)).commutes a
    rw [MvPolynomial.algebraMap_eq] at hc
    have h1 : SchemesCurvesNs228.mvpolyPolyDef_446 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.C a) = MvPolynomial.C (schemeDef_282 k p W a) := by
      rw [hc, MvPolynomial.algebraMap_apply, schemes_curves_eq_of_scheme_lem_832]
    rw [h_step_hyp_9744]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, mvpoly_poly_eq_of_scheme_lem_6 hW h e g hg, schemes_curves_eq_of_scheme_lem_148]
  have h_step_hyp_60080 : ∀ j : Fin m, χ (MvPolynomial.X (Sum.inl (ULift.up j)))
      = (h.appLE W V e).hom (coreArithmeticDef_1054.artinGaloisDef_50 j) := by
    intro j
    have h1 : SchemesCurvesNs228.mvpolyPolyDef_446 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.X (Sum.inl (ULift.up j)))
        = MvPolynomial.C (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, W)
            (ULift.up j)) := by
      rw [← SchemesCurvesNs228.mvpoly_poly_eq_lem_250]
      exact SchemesCurvesNs228.mvpoly_poly_eq_lem_1332 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W) (ULift.up j)
    rw [h_step_hyp_9744]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, coreArithmeticDef_1054.schemes_curves_eq_lem_2532 j, mvpoly_poly_eq_of_scheme_lem_6 hW h e g hg]
  let _ : Algebra k Γ(Y, V) := schemesCurvesDef_540 k (h ≫ p) V
  have : Algebra.FiniteType k Γ(Y, V) := SchemesCurvesStruct140 p h hV
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [schemes_curves_eq_of_scheme_lem_832, MvPolynomial.algebraMap_eq]
      exact (h_step_hyp_39564 a).symm)
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V)
  have : IsNoetherianRing (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) :=
    inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h_step_hyp_3622 : χ.Etale := schemes_curves_prop_lem_708 χ inferInstance inferInstance
  refine ⟨χ.comp (MvPolynomial.renameEquiv k (schemesCurvesDef_508 m d)).toRingEquiv.toRingHom,
    schemes_curves_prop_lem_1638 χ (MvPolynomial.renameEquiv k (schemesCurvesDef_508 m d)).toRingEquiv h_step_hyp_3622,
    ?_, ?_⟩
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact h_step_hyp_39564 a
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [schemes_curves_eq_lem_414]
    exact h_step_hyp_60080 j

private theorem ideal_exists_lem_54 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (y : Y) (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (d : ℕ) (c' : SchemesCurvesNs632 (h ≫ p) V (m + d)) (hVU : V ≤ h ⁻¹ᵁ U),
      IsAffineOpen V ∧ y ∈ V ∧
      (∀ j : Fin m, c'.artinGaloisDef_50 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.artinGaloisDef_50 j)) ∧
      (∀ D : X.IdealSheafData, idealSchemeIdealDef_4 D U = ⊤ → idealSchemeIdealDef_4 (D.comap h) V = ⊤) ∧
      (∀ (D : X.IdealSheafData) (S : Finset (Fin m)), idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 S →
        idealSchemeIdealDef_4 (D.comap h) V = c'.mvpolyPolyIdealDef_54 (S.map (Fin.castAddEmb d))) := by
  obtain ⟨W, V, d, e, hW, hV, hyV, hWU, -, g, h_le_hyp_1368, matrix_linear_mem_lem_2216⟩ :=
    PolynomialRingsNs1664.scheme_eq_lem_154 h y U hy ⊤ (by trivial)
  obtain ⟨ψ, h_step_hyp_2658, h_step_hyp_14316, h_step_hyp_46422⟩ := mvpoly_poly_prop_of_scheme_lem_2 p h hW (c.core_arithmetic_prop_of_inj_lem hWU) hV e g h_le_hyp_1368 matrix_linear_mem_lem_2216
  have hVU : V ≤ h ⁻¹ᵁ U := fun z hz => hWU (e hz)
  set v : ULift.{u} (Fin (m + d)) → Γ(V.toScheme, ⊤) :=
    fun i => V.topIso.inv.hom (ψ (MvPolynomial.X i)) with h_step_hyp_52626
  have h_step_hyp_35400 : Etale (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v) :=
    schemes_curves_eq_of_mvpoly_poly_lem_18 (h ≫ p) hV ψ h_step_hyp_14316 h_step_hyp_2658
      (y := fun i => ψ (MvPolynomial.X i)) (hX := fun _ => rfl)
  have h_step_hyp_34950 : ∀ j : Fin m,
      (SchemesCurvesNs632.matrixLinearDef_706 (h ≫ p) V v h_step_hyp_35400).artinGaloisDef_50 (Fin.castAdd d j)
        = ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j))) := by
    intro j
    rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584,
      show (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (Fin.castAdd d j)))
          = v (ULift.up (Fin.castAdd d j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [h_step_hyp_52626]
    exact schemes_curves_eq_of_scheme_lem_1030 V _
  refine ⟨V, d, SchemesCurvesNs632.matrixLinearDef_706 (h ≫ p) V v h_step_hyp_35400, hVU, hV, hyV, ?_, ?_, ?_⟩
  · intro j
    refine (h_step_hyp_34950 j).trans ((h_step_hyp_46422 j).trans ?_)
    rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 c hWU j]
    have h5 := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, V) => φ.hom (c.artinGaloisDef_50 j))
      (schemes_curves_eq_lem_906 h hWU e hVU)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h5
    exact h5.symm
  · intro D hD
    have h1 : idealSchemeIdealDef_4 D W = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_806 D hWU hD
    have h2 : D.ideal ⟨W, hW⟩ = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_966 hW D h1
    have h3 : (D.comap h).ideal ⟨V, hV⟩ = ⊤ := by
      rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_top]
    exact schemes_curves_eq_of_ideal_scheme_lem_296 hV (D.comap h) h3
  · intro D S hD
    have h1 : idealSchemeIdealDef_4 D W = (c.core_arithmetic_prop_of_inj_lem hWU).mvpolyPolyIdealDef_54 S :=
      schemes_curves_eq_of_ideal_lem_314 hWU c D S hD
    have h2 : D.ideal ⟨W, hW⟩
        = Ideal.span ((c.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 '' (S : Set (Fin m))) :=
      SchemesCurvesNs632.ideal_eq_lem_158 (c.core_arithmetic_prop_of_inj_lem hWU) hW D S h1
    apply schemes_curves_eq_of_ideal_scheme_lem_210 hV
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_span]
    congr 1
    rw [Finset.coe_map, Set.image_image, Set.image_image]
    have h_zmod_eq_hyp_14 : ∀ i : Fin m, (h.appLE W V e).hom ((c.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 i)
        = (SchemesCurvesNs632.matrixLinearDef_706 (h ≫ p) V v h_step_hyp_35400).artinGaloisDef_50 (Fin.castAddEmb d i) := by
      intro i
      rw [Fin.castAddEmb_apply]
      exact ((h_step_hyp_34950 i).trans (h_step_hyp_46422 i)).symm
    exact Set.image_congr (fun i _ => h_zmod_eq_hyp_14 i)

theorem schemes_curves_eq_lem_2452 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (y : Y)
    (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (hVU : V ≤ h ⁻¹ᵁ U) (d : ℕ) (c' : SchemesCurvesNs632 (h ≫ p) V (m + d)),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.artinGaloisDef_50 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.artinGaloisDef_50 j) := by
  obtain ⟨V, d, c', hVU, hV, hyV, h_step_hyp_46074, -, -⟩ := ideal_exists_lem_54 p h c y hy
  exact ⟨V, hVU, d, c', hV, hyV, h_step_hyp_46074⟩

theorem schemes_curves_prop_of_ideal_lem_22 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    IsIdealSchemePropPred2 (h ≫ p) (D.comap h) := by
  obtain ⟨i, hi, h_lt_hyp_2190⟩ := List.mem_iff_getElem.1 hD
  refine schemes_curves_prop_of_ideal_lem_132 (D.comap h) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := ((schemes_curves_prop_of_ideal_scheme_lem_582 p E).1 hE).2 (h.base y)
  obtain ⟨V, d, c', _, _, hyV, _, htop, h_step_hyp_7084⟩ := ideal_exists_lem_54 p h c y hxU
  refine ⟨V, hyV, m + d, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_lt_hyp_2190] at h1
      exact htop D h1
  | some t =>
      right
      refine ⟨Fin.castAdd d t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_lt_hyp_2190] at h1
      have h2 := h_step_hyp_7084 D {t} h1
      rw [Finset.map_singleton, Fin.castAddEmb_apply] at h2
      exact h2

private theorem schemes_curves_prop_of_ideal_lem_134 (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (E : List X.IdealSheafData) {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (a : ℕ → Option (Fin m))
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → idealSchemeIdealDef_4 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      idealSchemeIdealDef_4 E[i] U = c.mvpolyPolyIdealDef_54 {t})
    {V : Y.Opens} {d : ℕ} (c' : SchemesCurvesNs632 (h ≫ p) V (m + d))
    (htop : ∀ D : X.IdealSheafData, idealSchemeIdealDef_4 D U = ⊤ → idealSchemeIdealDef_4 (D.comap h) V = ⊤)
    (h_step_hyp_7084 : ∀ (D : X.IdealSheafData) (S : Finset (Fin m)), idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 S →
      idealSchemeIdealDef_4 (D.comap h) V = c'.mvpolyPolyIdealDef_54 (S.map (Fin.castAddEmb d))) :
    (∀ i < (E.map (fun D => D.comap h)).length, ∀ j < (E.map (fun D => D.comap h)).length,
        ∀ t : Fin (m + d), Option.map (Fin.castAdd d) (a i) = some t →
          Option.map (Fin.castAdd d) (a j) = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length),
          Option.map (Fin.castAdd d) (a i) = none →
          idealSchemeIdealDef_4 (E.map (fun D => D.comap h))[i] V = ⊤) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length) (t : Fin (m + d)),
          Option.map (Fin.castAdd d) (a i) = some t →
          idealSchemeIdealDef_4 (E.map (fun D => D.comap h))[i] V = c'.mvpolyPolyIdealDef_54 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    have hi' : i < E.length := by simpa using hi
    have hj' : j < E.length := by simpa using hj
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      cases haj : a j with
      | none => rw [haj] at h2; simp at h2
      | some t₂ =>
        rw [hai] at h1
        rw [haj] at h2
        have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
        have e2 : Fin.castAdd d t₂ = t := Option.some.inj h2
        have ht : t₁ = t₂ := (Fin.castAddEmb d).injective (by
          rw [Fin.castAddEmb_apply, Fin.castAddEmb_apply, e1, e2])
        exact hinj i hi' j hj' t₁ hai (by rw [haj, ht])
  · intro i hi hni
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => exact htop _ (hnone i hi' hai)
    | some _ => rw [hai] at hni; simp at hni
  · intro i hi t h1
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      rw [hai] at h1
      have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
      have h2 := h_step_hyp_7084 _ {t₁} (hsome i hi' t₁ hai)
      rw [Finset.map_singleton, Fin.castAddEmb_apply, e1] at h2
      exact h2

theorem schemes_curves_eq_of_ideal_lem_64 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    SchemesCurvesNs108 (h ≫ p) (E.map (fun D => D.comap h)) := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := hD
    exact schemes_curves_prop_of_ideal_lem_22 p h E hE D₀ h_eq_hyp_3386
  · intro y
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := ((schemes_curves_prop_of_ideal_scheme_lem_582 p E).1 hE).2 (h.base y)
    obtain ⟨V, d, c', _, _, hyV, _, htop, h_step_hyp_7084⟩ := ideal_exists_lem_54 p h c y hxU
    have hL := schemes_curves_prop_of_ideal_lem_134 p h E c a hinj hnone hsome c' htop h_step_hyp_7084
    exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i),
      hL.1, hL.2.1, hL.2.2⟩

theorem schemes_curves_prop_of_ideal_lem_14 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (H : X.IdealSheafData) (hH : SchemesCurvesNs108 p [H]) :
    SchemesCurvesNs108 (h ≫ p) [H.comap h] := by
  have hcomp := schemes_curves_eq_of_ideal_lem_64 p h [H] hH
  rw [List.map_cons, List.map_nil] at hcomp
  exact hcomp

private theorem supp_mem_of_ideal_lem_4 (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y)
    (hy : y ∈ (I.comap f).support) : f.base y ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
  exact hy

theorem schemes_curves_eq_of_ideal_lem_254 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) :
    SchemesCurvesBaseNs2 (h ≫ p) (Z.comap h) (E.map (fun D => D.comap h)) := by
  intro y hy
  have h_step_hyp_54742 : h.base y ∈ Z.support := supp_mem_of_ideal_lem_4 h Z y hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := IsConvexMeasureExistsPred82 (h.base y) h_step_hyp_54742
  obtain ⟨V, d, c', _, _, hyV, _, htop, h_step_hyp_7084⟩ := ideal_exists_lem_54 p h c y hxU
  have hL := schemes_curves_prop_of_ideal_lem_134 p h E c a hinj hnone hsome c' htop h_step_hyp_7084
  exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i), S.map (Fin.castAddEmb d),
    hL.1, hL.2.1, hL.2.2, h_step_hyp_7084 Z S hZU⟩

end SchemesCurvesNs936
