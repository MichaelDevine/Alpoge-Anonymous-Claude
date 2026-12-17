import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMvpolyRingHom4
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.MvPolynomial.MvpolyRingHomAlgHom
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeMvpolyRingHomEq
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace AuxNs6572

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem eq_of_scheme_lem_243 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ} (f : A ⟶ B)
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
    apply Scheme.eq_of_scheme_lem_463
  rw [h1, h2, h3]

private theorem eq_of_scheme_lem_460 {Z : Scheme.{u}} (V : Z.Opens) (x : Γ(Z, V)) :
    V.topIso.hom.hom (V.topIso.inv.hom x) = x :=
  V.topIso.commRingCatIsoToRingEquiv.right_inv x

private theorem eq_of_scheme_lem_391 {Z : Scheme.{u}} (V : Z.Opens) :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  simp
  apply Scheme.eq_of_scheme_lem_463

private theorem aux_eq_lem_3807 (f : Y ⟶ X) {U W : X.Opens} {V : Y.Opens} (hWU : W ≤ U)
    (e : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hVU = X.presheaf.map (homOfLE hWU).op ≫ f.appLE W V e := by
  rw [Scheme.Hom.map_appLE]

private theorem of_ring_hom_lem_221 {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (e : A ≃+* B) (hf : f.Etale) : (f.comp e.toRingHom).Etale :=
  RingHom.Etale.respectsIso.2 f e hf

private def auxDef_7801 (m d : ℕ) :
    ULift.{u} (Fin (m + d)) ≃ ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

private theorem aux_eq_lem_1805 (m d : ℕ) (j : Fin m) :
    auxDef_7801 m d (ULift.up (Fin.castAdd d j)) = Sum.inl (ULift.up j) := by
  simp [auxDef_7801]

private theorem of_ring_hom_lem_104 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (h1 : @Algebra.FormallyEtale A B _ _ f.toAlgebra)
    (h2 : @Algebra.FinitePresentation A B _ _ f.toAlgebra) : f.Etale :=
  @Algebra.Etale.mk A B _ _ f.toAlgebra h1 h2

private theorem eq_of_ideal_ring_hom_lem_18 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : ∀ x, g (f x) = x) (I : Ideal A) (hI : Ideal.map f I = ⊤) : I = ⊤ := by
  have h2 : Ideal.map g (Ideal.map f I) = I := by
    rw [Ideal.map_map]
    have hc : g.comp f = RingHom.id A := RingHom.ext hgf
    rw [hc, Ideal.map_id]
  rw [hI, Ideal.map_top] at h2
  exact h2.symm

private theorem eq_of_scheme_sheaf_lem_100 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    schemeSheafComapDef_13 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [comap_eq_of_scheme_sheaf_lem_196,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1,
    hD, Ideal.map_top]
  simp

private theorem eq_of_scheme_sheaf_lem_331 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : schemeSheafComapDef_13 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, ← comap_eq_of_scheme_sheaf_lem_196, hD]
    simp
  rw [eq_of_scheme_lem_391] at h1
  exact eq_of_ideal_ring_hom_lem_18 _ V.topIso.hom.hom (eq_of_scheme_lem_460 V) _ h1

private theorem of_scheme_lem_266 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {V : Y.Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ(Y, V) _ _ (schemeDef_172 k (h ≫ p) V) :=
  @of_scheme_alg_hom_lem_6 k _ Y (h ≫ p) _ ⟨V, hV⟩ (schemeDef_172 k (h ≫ p) V)
    (alg_hom_eq_of_scheme_lem_2 k (h ≫ p) V)

private theorem aux_lem_20661 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} (aux_sym_3954 : AuxNs4495 p W m)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) {d : ℕ}
    (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme) (h_step_5022 : Etale g)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (m + d))) k →+* Γ(Y, V),
      ψ.Etale ∧ (∀ a : k, ψ (MvPolynomial.C a) = schemeRingHomDef_31 k (h ≫ p) V a) ∧
        ∀ j : Fin m, ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j)))
          = (h.appLE W V e).hom (aux_sym_3954.aux_sym_271 j) := by
  have := h_step_5022
  let _ : Algebra k Γ(X, W) := schemeDef_172 k p W
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := aux_sym_3954.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := aux_sym_3954.aux_lem_406
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    aux_sym_3954.mvpoly_lem_263 hW
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    mvpoly_lem_299 hW hV g
  set χ : MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k →+* Γ(Y, V) :=
    (mvpolyRingHomEvalDef_4 hW g).comp
      (AuxNs1605.mvpolyAlgHomAevalDef_10 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)).toRingHom
    with h_step_8569
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) := χ.toAlgebra
  let _ := AuxNs1605.mvpolyDef_281 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
  have : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [AuxNs1605.mvpoly_alg_hom_eq_lem_7]
      rfl)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) :=
    AuxNs1605.mvpoly_lem_279 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
      Γ(Y, V)
  have h_step_34940 : ∀ a : k, χ (MvPolynomial.C a) = schemeRingHomDef_31 k (h ≫ p) V a := by
    intro a
    have hc := (AuxNs1605.mvpolyAlgHomAevalDef_10 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W)).commutes a
    rw [MvPolynomial.algebraMap_eq] at hc
    have h1 : AuxNs1605.mvpolyAlgHomAevalDef_10 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.C a) = MvPolynomial.C (schemeRingHomDef_31 k p W a) := by
      rw [hc, MvPolynomial.algebraMap_apply, alg_hom_eq_of_scheme_lem_2]
    rw [h_step_8569]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, mvpoly_eq_lem_180 hW h e g hg, eq_of_scheme_lem_78]
  have h_step_53184 : ∀ j : Fin m, χ (MvPolynomial.X (Sum.inl (ULift.up j)))
      = (h.appLE W V e).hom (aux_sym_3954.aux_sym_271 j) := by
    intro j
    have h1 : AuxNs1605.mvpolyAlgHomAevalDef_10 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.X (Sum.inl (ULift.up j)))
        = MvPolynomial.C (AuxNs1605.aux_sym_271 k (ULift.{u} (Fin m)) Γ(X, W)
            (ULift.up j)) := by
      rw [← AuxNs1605.mvpoly_alg_hom_eq_lem_7]
      exact AuxNs1605.mvpoly_alg_hom_eq_lem_31 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W) (ULift.up j)
    rw [h_step_8569]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, aux_sym_3954.aux_eq_lem_10288 j, mvpoly_eq_lem_180 hW h e g hg]
  let _ : Algebra k Γ(Y, V) := schemeDef_172 k (h ≫ p) V
  have : Algebra.FiniteType k Γ(Y, V) := of_scheme_lem_266 p h hV
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [alg_hom_eq_of_scheme_lem_2, MvPolynomial.algebraMap_eq]
      exact (h_step_34940 a).symm)
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V)
  have : IsNoetherianRing (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) :=
    inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h_step_3181 : χ.Etale := of_ring_hom_lem_104 χ inferInstance inferInstance
  refine ⟨χ.comp (MvPolynomial.renameEquiv k (auxDef_7801 m d)).toRingEquiv.toRingHom,
    of_ring_hom_lem_221 χ (MvPolynomial.renameEquiv k (auxDef_7801 m d)).toRingEquiv h_step_3181,
    ?_, ?_⟩
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact h_step_34940 a
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [aux_eq_lem_1805]
    exact h_step_53184 j

private theorem sheaf_finset_le_of_scheme_lem (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) (y : Y) (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (d : ℕ) (c' : AuxNs4495 (h ≫ p) V (m + d)) (hVU : V ≤ h ⁻¹ᵁ U),
      IsAffineOpen V ∧ y ∈ V ∧
      (∀ j : Fin m, c'.aux_sym_271 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.aux_sym_271 j)) ∧
      (∀ D : X.IdealSheafData, schemeSheafComapDef_13 D U = ⊤ → schemeSheafComapDef_13 (D.comap h) V = ⊤) ∧
      (∀ (D : X.IdealSheafData) (S : Finset (Fin m)), schemeSheafComapDef_13 D U = c.finsetDef_119 S →
        schemeSheafComapDef_13 (D.comap h) V = c'.finsetDef_119 (S.map (Fin.castAddEmb d))) := by
  obtain ⟨W, V, d, e, hW, hV, hyV, hWU, -, g, h_step_5022, aux_sym_8786⟩ :=
    aux_sym_7744.le_of_scheme_lem_31 h y U hy ⊤ (by trivial)
  obtain ⟨ψ, h_step_2292, h_step_12616, h_step_41002⟩ := aux_lem_20661 p h hW (c.aux_decl_105 hWU) hV e g h_step_5022 aux_sym_8786
  have hVU : V ≤ h ⁻¹ᵁ U := fun z hz => hWU (e hz)
  set v : ULift.{u} (Fin (m + d)) → Γ(V.toScheme, ⊤) :=
    fun i => V.topIso.inv.hom (ψ (MvPolynomial.X i)) with h_step_46596
  have h_step_31211 : Etale (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v) :=
    of_scheme_mvpoly_lem (h ≫ p) hV ψ h_step_12616 h_step_2292
      (y := fun i => ψ (MvPolynomial.X i)) (hX := fun _ => rfl)
  have h_step_30812 : ∀ j : Fin m,
      (AuxNs4495.auxDef_6349 (h ≫ p) V v h_step_31211).aux_sym_271 (Fin.castAdd d j)
        = ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j))) := by
    intro j
    rw [AuxNs4495.aux_lem_19845, AuxNs4495.eq_of_scheme_lem_270,
      show (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (Fin.castAdd d j)))
          = v (ULift.up (Fin.castAdd d j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [h_step_46596]
    exact eq_of_scheme_lem_460 V _
  refine ⟨V, d, AuxNs4495.auxDef_6349 (h ≫ p) V v h_step_31211, hVU, hV, hyV, ?_, ?_, ?_⟩
  · intro j
    refine (h_step_30812 j).trans ((h_step_41002 j).trans ?_)
    rw [AuxNs4495.eq_of_scheme_lem_239 c hWU j]
    have h5 := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, V) => φ.hom (c.aux_sym_271 j))
      (aux_eq_lem_3807 h hWU e hVU)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h5
    exact h5.symm
  · intro D hD
    have h1 : schemeSheafComapDef_13 D W = ⊤ := eq_of_scheme_sheaf_lem_278 D hWU hD
    have h2 : D.ideal ⟨W, hW⟩ = ⊤ := eq_of_scheme_sheaf_lem_331 hW D h1
    have h3 : (D.comap h).ideal ⟨V, hV⟩ = ⊤ := by
      rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_top]
    exact eq_of_scheme_sheaf_lem_100 hV (D.comap h) h3
  · intro D S hD
    have h1 : schemeSheafComapDef_13 D W = (c.aux_decl_105 hWU).finsetDef_119 S :=
      eq_of_sheaf_finset_lem_3 hWU c D S hD
    have h2 : D.ideal ⟨W, hW⟩
        = Ideal.span ((c.aux_decl_105 hWU).aux_sym_271 '' (S : Set (Fin m))) :=
      AuxNs4495.ideal_eq_of_sheaf_finset_lem (c.aux_decl_105 hWU) hW D S h1
    apply eq_of_scheme_sheaf_lem_72 hV
    rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_span]
    congr 1
    rw [Finset.coe_map, Set.image_image, Set.image_image]
    have h_step_12015 : ∀ i : Fin m, (h.appLE W V e).hom ((c.aux_decl_105 hWU).aux_sym_271 i)
        = (AuxNs4495.auxDef_6349 (h ≫ p) V v h_step_31211).aux_sym_271 (Fin.castAddEmb d i) := by
      intro i
      rw [Fin.castAddEmb_apply]
      exact ((h_step_30812 i).trans (h_step_41002 i)).symm
    exact Set.image_congr (fun i _ => h_step_12015 i)

theorem le_of_scheme_lem_48 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) (y : Y)
    (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (hVU : V ≤ h ⁻¹ᵁ U) (d : ℕ) (c' : AuxNs4495 (h ≫ p) V (m + d)),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.aux_sym_271 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.aux_sym_271 j) := by
  obtain ⟨V, d, c', hVU, hV, hyV, h_step_40667, -, -⟩ := sheaf_finset_le_of_scheme_lem p h c y hy
  exact ⟨V, hVU, d, c', hV, hyV, h_step_40667⟩

theorem comap_of_scheme_sheaf_lem_10 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    schemeSheafDef_14 (h ≫ p) (D.comap h) := by
  obtain ⟨i, hi, h_step_53596⟩ := List.mem_iff_getElem.1 hD
  refine of_sheaf_lem_19 (D.comap h) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := ((iff_of_scheme_sheaf_lem_39 p E).1 hE).2 (h.base y)
  obtain ⟨V, d, c', _, _, hyV, _, htop, h_step_6203⟩ := sheaf_finset_le_of_scheme_lem p h c y hxU
  refine ⟨V, hyV, m + d, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_step_53596] at h1
      exact htop D h1
  | some t =>
      right
      refine ⟨Fin.castAdd d t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_step_53596] at h1
      have h2 := h_step_6203 D {t} h1
      rw [Finset.map_singleton, Fin.castAddEmb_apply] at h2
      exact h2

private theorem option_comap_lt_of_scheme_lem_4 (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (E : List X.IdealSheafData) {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (a : ℕ → Option (Fin m))
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → schemeSheafComapDef_13 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      schemeSheafComapDef_13 E[i] U = c.finsetDef_119 {t})
    {V : Y.Opens} {d : ℕ} (c' : AuxNs4495 (h ≫ p) V (m + d))
    (htop : ∀ D : X.IdealSheafData, schemeSheafComapDef_13 D U = ⊤ → schemeSheafComapDef_13 (D.comap h) V = ⊤)
    (h_step_6203 : ∀ (D : X.IdealSheafData) (S : Finset (Fin m)), schemeSheafComapDef_13 D U = c.finsetDef_119 S →
      schemeSheafComapDef_13 (D.comap h) V = c'.finsetDef_119 (S.map (Fin.castAddEmb d))) :
    (∀ i < (E.map (fun D => D.comap h)).length, ∀ j < (E.map (fun D => D.comap h)).length,
        ∀ t : Fin (m + d), Option.map (Fin.castAdd d) (a i) = some t →
          Option.map (Fin.castAdd d) (a j) = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length),
          Option.map (Fin.castAdd d) (a i) = none →
          schemeSheafComapDef_13 (E.map (fun D => D.comap h))[i] V = ⊤) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length) (t : Fin (m + d)),
          Option.map (Fin.castAdd d) (a i) = some t →
          schemeSheafComapDef_13 (E.map (fun D => D.comap h))[i] V = c'.finsetDef_119 {t}) := by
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
      have h2 := h_step_6203 _ {t₁} (hsome i hi' t₁ hai)
      rw [Finset.map_singleton, Fin.castAddEmb_apply, e1] at h2
      exact h2

theorem comap_of_scheme_sheaf_lem_19 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    AuxNs918 (h ≫ p) (E.map (fun D => D.comap h)) := by
  rw [iff_of_scheme_sheaf_lem_39]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_step_19176, rfl⟩ := hD
    exact comap_of_scheme_sheaf_lem_10 p h E hE D₀ h_step_19176
  · intro y
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := ((iff_of_scheme_sheaf_lem_39 p E).1 hE).2 (h.base y)
    obtain ⟨V, d, c', _, _, hyV, _, htop, h_step_6203⟩ := sheaf_finset_le_of_scheme_lem p h c y hxU
    have hL := option_comap_lt_of_scheme_lem_4 p h E c a hinj hnone hsome c' htop h_step_6203
    exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i),
      hL.1, hL.2.1, hL.2.2⟩

theorem comap_of_scheme_sheaf_lem_7 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (H : X.IdealSheafData) (hH : AuxNs918 p [H]) :
    AuxNs918 (h ≫ p) [H.comap h] := by
  have hcomp := comap_of_scheme_sheaf_lem_19 p h [H] hH
  rw [List.map_cons, List.map_nil] at hcomp
  exact hcomp

private theorem mem_of_sheaf_comap_lem (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y)
    (hy : y ∈ (I.comap f).support) : f.base y ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
  exact hy

theorem aux_sym_5408 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) :
    AuxNs3933 (h ≫ p) (Z.comap h) (E.map (fun D => D.comap h)) := by
  intro y hy
  have h_step_48475 : h.base y ∈ Z.support := mem_of_sheaf_comap_lem h Z y hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := aux_sym_5944 (h.base y) h_step_48475
  obtain ⟨V, d, c', _, _, hyV, _, htop, h_step_6203⟩ := sheaf_finset_le_of_scheme_lem p h c y hxU
  have hL := option_comap_lt_of_scheme_lem_4 p h E c a hinj hnone hsome c' htop h_step_6203
  exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i), S.map (Fin.castAddEmb d),
    hL.1, hL.2.1, hL.2.2, h_step_6203 Z S hZU⟩

end AuxNs6572
