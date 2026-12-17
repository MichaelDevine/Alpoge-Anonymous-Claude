import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeCompactISup
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeMod3
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeCompactExists
import Reductions.Scheme.SchemeMod21
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafComap4
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafComap13
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeLocalizationRingHomEq
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeComapEq3
import Reductions.Scheme.SchemeSheafComapEq2
import Reductions.Scheme.SchemeMod16
import Reductions.Scheme.SchemeMod14
import Reductions.Scheme.SchemeSheafIdealEq5
import Reductions.Scheme.SchemeRingHomEq
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeISup
import Reductions.Scheme.SchemeMod15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeDef_231 (B : AuxNs2866.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_1632] [AlgebraicGeometry.QuasiCompact aux_sym_1632]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u],
    u ≫ aux_sym_9633 = aux_sym_1632 → AuxNs3978 u (B k V aux_sym_1632) (B k Y aux_sym_9633)

theorem aux_lem_12281 (A : schemeSheafListDef_50.{u})
    (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595)
    (hcmp : schemeDef_123.{u}) :
    schemeDef_231 (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) := by
  intro k _ _ Y V aux_sym_9633 aux_sym_1632 _ _ _ _ _ _ _ _ u r _ hu
  exact of_scheme_lem_143 A hAlg hw h_step_13798 h_step_27617 aux_sym_4595 hex hcmp
    k Y V aux_sym_9633 aux_sym_1632 u r hu

private theorem of_scheme_lem_23 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r f]
    [AlgebraicGeometry.SmoothOfRelativeDimension 0 g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (r + 0) (f ≫ g) := inferInstance
  simpa using h

private theorem of_scheme_lem_277 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension 0 f]
    [AlgebraicGeometry.SmoothOfRelativeDimension r g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (0 + r) (f ≫ g) := inferInstance
  simpa using h

private theorem le_of_scheme_lem_49 {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : X.Opens) (U₀ : Y.Opens)
    (W : Z.toScheme.Opens) (e : W ≤ (Z.ι ≫ f) ⁻¹ᵁ U₀) : Z.ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := by
  rintro x ⟨w, hw, rfl⟩
  simpa using e hw

private theorem scheme_lem_53 (r : ℕ) :
    MorphismProperty.RespectsIso
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have hL : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact of_scheme_lem_277 i f r
  have hR : MorphismProperty.RespectsRight
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact of_scheme_lem_23 f i r
  exact ⟨⟩

private theorem of_scheme_i_sup_lem (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (H : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension r ((U i).ι ≫ f)) :
    AlgebraicGeometry.SmoothOfRelativeDimension r f := by
  refine ⟨fun x => ?_⟩
  have htop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hU] at htop
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  obtain ⟨H'⟩ := H i
  obtain ⟨U₀, hU₀, W, hW, hxW, e, aux_sym_4595⟩ := H' ⟨x, hi⟩
  have e' : (U i).ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := le_of_scheme_lem_49 f (U i) U₀ W e
  have hle : W ≤ (U i).ι ⁻¹ᵁ ((U i).ι ''ᵁ W) := by
    intro w hw
    exact ⟨w, hw, rfl⟩
  refine ⟨U₀, hU₀, (U i).ι ''ᵁ W, hW.image_of_isOpenImmersion (U i).ι,
    ⟨⟨x, hi⟩, hxW, rfl⟩, e', ?_⟩
  have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι f U₀ ((U i).ι ''ᵁ W) W e' hle
  have h2 := Scheme.Opens.ι_appLE (U i) ((U i).ι ''ᵁ W) W hle
  have h3 : X.presheaf.map (homOfLE (le_refl ((U i).ι ''ᵁ W))).op
      = 𝟙 (X.presheaf.obj (Opposite.op ((U i).ι ''ᵁ W))) := by
    simp
  have h23 := h2.trans h3
  have key : ((U i).ι ≫ f).appLE U₀ W e = f.appLE U₀ ((U i).ι ''ᵁ W) e' :=
    h1.symm.trans ((congrArg (fun m => f.appLE U₀ ((U i).ι ''ᵁ W) e' ≫ m) h23).trans
      (Category.comp_id _))
  exact Eq.mp (congrArg (fun m =>
    RingHom.IsStandardSmoothOfRelativeDimension r (CommRingCat.Hom.hom m)) key) aux_sym_4595

private theorem scheme_lem_97 (r : ℕ) :
    AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have := scheme_lem_53 r
  refine AlgebraicGeometry.IsZariskiLocalAtSource.mk' ?_ ?_
  · intro X Y f U hf
    have := hf
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 U.ι := inferInstance
    exact of_scheme_lem_277 U.ι f r
  · intro X Y f ι U hU H
    exact of_scheme_i_sup_lem r f U hU H

theorem of_scheme_lem_89 {X' X : Scheme.{u}} (φ : X' ⟶ X) (r : ℕ)
    [AlgebraicGeometry.SmoothOfRelativeDimension r φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    AlgebraicGeometry.SmoothOfRelativeDimension r (schemeDef_222 φ U V β hβ) := by
  have := scheme_lem_97 r
  have h : ∀ a : κ, AlgebraicGeometry.SmoothOfRelativeDimension r
      (φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)) := by
    intro a
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0
        (Sigma.ι (fun i => (U i).toScheme) (β a)) := inferInstance
    exact of_scheme_lem_23 _ _ r
  exact AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc h

theorem scheme_eq_lem_85 {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by
  have h_step_31711 : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have h_step_55992 : CompactSpace ↥X' := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨ι, hι, U, h_step_32797, h_step_16406⟩ := i_sup_eq_of_scheme_compact_lem X
  have : Finite ι := hι
  obtain ⟨κ, hκ, V, β, h_step_24819, hβ, h_step_11698⟩ := i_sup_le_of_scheme_compact_lem φ U h_step_16406
  have : Finite κ := hκ
  have h_step_45073 : AlgebraicGeometry.IsAffine (schemeDef_241 X U) := of_scheme_lem_150 X U h_step_32797
  have h_step_36484 : AlgebraicGeometry.IsAffine (schemeDef_241 X' V) := of_scheme_lem_150 X' V h_step_24819
  have h_step_37944 : CompactSpace ↥(schemeDef_241 X U) := inferInstance
  have h_step_40228 : CompactSpace ↥(schemeDef_241 X' V) := inferInstance
  exact ⟨schemeDef_241 X U, schemeDef_161 X U ≫ f, schemeDef_161 X U,
    schemeDef_241 X' V, schemeDef_161 X' V ≫ f', schemeDef_161 X' V,
    schemeDef_222 φ U V β hβ,
    h_step_45073, inferInstance, inferInstance,
    of_scheme_compact_lem (schemeDef_161 X U ≫ f), inferInstance,
    surjective_of_scheme_i_sup_lem_2 X U h_step_16406, rfl,
    h_step_36484, inferInstance, inferInstance,
    of_scheme_compact_lem (schemeDef_161 X' V ≫ f'), inferInstance,
    surjective_of_scheme_i_sup_lem_2 X' V h_step_11698, rfl,
    of_scheme_lem_89 φ r U V β hβ,
    eq_of_scheme_lem_11 φ U V β hβ,
    (by rw [← Category.assoc, eq_of_scheme_lem_11, Category.assoc, hφ])⟩

theorem of_scheme_lem_108 (B : AuxNs2866.{u})
    (hB : schemeDef_231 B) (R : schemeDef_214.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], schemeDef_54 B k Y p (R k Y p)) :
    schemeDef_281 R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  obtain ⟨W, q, c, W', q', c', ψ, h_step_45073, h_step_20367, h_step_14719, h_step_9091, h_step_28304, h_step_26642, h_step_9736,
    h_step_36484, h_step_2356, h_step_1028, h_step_31731, h_step_16093, h_step_24883, h_step_2113, h_step_21763, h_step_20513, h_step_12147⟩ :=
    scheme_eq_lem_85 f f' φ r hφ
  have := h_step_45073
  have := h_step_20367
  have := h_step_14719
  have := h_step_9091
  have := h_step_28304
  have := h_step_26642
  have := h_step_36484
  have := h_step_2356
  have := h_step_1028
  have := h_step_31731
  have := h_step_16093
  have := h_step_24883
  have := h_step_21763
  have h_step_24536 : AlgebraicGeometry.Smooth φ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r φ
  have h_step_19027 : AlgebraicGeometry.Smooth ψ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r ψ
  have h_step_41312 : AlgebraicGeometry.Flat φ := inferInstance
  have h_step_28203 : AlgebraicGeometry.Flat ψ := inferInstance
  have h_step_34626 : AlgebraicGeometry.Flat c' := inferInstance
  have hcs : ∀ y : ↥X, ∃ w, c w = y := fun y => h_step_26642.surj y
  have h_step_53635 : ∀ y : ↥X', ∃ w, c' w = y := fun y => h_step_24883.surj y
  have hA : AuxNs1146 c (B k W q) (R k X f) := hR k X f W q c h_step_9736 hcs
  have hA' : AuxNs1146 c' (B k W' q') (R k X' f') := hR k X' f' W' q' c' h_step_2113 h_step_53635
  have hC : AuxNs3978 ψ (B k W' q') (B k W q) := hB k W W' q q' ψ r h_step_12147
  have h1 : AuxNs1146 φ ((R k X f).schemeComapDef_4 φ) (R k X f) :=
    of_scheme_lem_425 (R k X f) φ
  have h2 : AuxNs1146 c' (((R k X f).schemeComapDef_4 φ).schemeComapDef_4 c')
      ((R k X f).schemeComapDef_4 φ) :=
    of_scheme_lem_425 ((R k X f).schemeComapDef_4 φ) c'
  have h3 : AuxNs1146 (c' ≫ φ) (((R k X f).schemeComapDef_4 φ).schemeComapDef_4 c')
      (R k X f) := h2.comp h1
  have h4 : AuxNs1146 ψ ((B k W q).schemeComapDef_4 ψ) (B k W q) :=
    of_scheme_lem_425 (B k W q) ψ
  have h5 : AuxNs1146 (c' ≫ φ) ((B k W q).schemeComapDef_4 ψ) (R k X f) := by
    have h_step_5302 : AuxNs1146 (ψ ≫ c) ((B k W q).schemeComapDef_4 ψ) (R k X f) := h4.comp hA
    rwa [h_step_20513] at h_step_5302
  have aux_sym_10106 := h3.aux_lem_392 h5
  have h7 := aux_sym_10106.aux_decl_619
  have h_step_21241 : AuxNs3978 ψ ((B k W q).schemeComapDef_4 ψ).aux_decl_619 (B k W q) := h4.of_scheme_lem_252
  have h_step_256 := hC.aux_decl_377 h_step_21241
  have h_step_42554 := h_step_256.trans h7.symm
  have h_step_11541 := h2.aux_decl_619
  have h12 := hA'.aux_sym_188 h_step_11541 h_step_42554
  have h13 : AuxNs3978 φ ((R k X f).schemeComapDef_4 φ).aux_decl_619 (R k X f) :=
    h1.of_scheme_lem_252
  exact h13.aux_lem_132 h12.symm

private theorem of_scheme_lem_196 (B : AuxNs2866.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      AuxNs491 k Y p (B k Y p))
    (h_step_26414 : schemeDef_118 B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : AuxStruct71 Y) (hc : schemeDef_54 B k Y p s) :
    AuxNs491 k Y p s := by
  obtain ⟨W, q, g, h_step_45073, h_step_20367, h_step_14719, h_step_9091, h_step_29053, hgsurj, hgq⟩ :=
    scheme_eq_lem_60 Y p
  have := h_step_45073
  have := h_step_20367
  have := h_step_14719
  have := h_step_9091
  have := h_step_29053
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : AuxNs1146 g (B k W q) s := hc W q g hgq hsurj
  have h2 : AuxNs1146 g (B k W q) (B k Y p) := h_step_26414 k Y W p q g hgq hsurj
  exact AuxNs491.aux_lem_132 k Y p (h2.aux_sym_188 h1 (AuxStruct71.of_scheme_lem_83 _)) (hres k Y p)

private theorem of_scheme_lem_264 (B : AuxNs2866.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      AuxNs491 k Y p (B k Y p))
    (h_step_26414 : schemeDef_118 B) (R : schemeDef_214.{u})
    (h_step_39996 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], schemeDef_54 B k Y p (R k Y p))
    (h_step_4411 : schemeDef_281 R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    AuxNs491 k X f (R k X f) := by
  have h_step_26701 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have h_step_21885 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := h_step_26701 i
    exact inferInstance
  have h_step_47438 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := h_step_26701 i
    exact inferInstance
  have h_step_34479 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact of_scheme_compact_lem (X.affineCover.f i ≫ f)
  have h_step_50624 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := h_step_26701 i
    exact inferInstance
  have d : AuxNs3964 k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := h_step_47438 i
          haveI := h_step_34479 i
          haveI := h_step_21885 i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := h_step_47438
        fld_765 := ?_ }
    · intro i
      have := h_step_47438 i
      have := h_step_34479 i
      have := h_step_21885 i
      have := h_step_50624 i
      exact h_step_4411 k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := h_step_47438 i
      have := h_step_34479 i
      have := h_step_21885 i
      exact of_scheme_lem_196 B hres h_step_26414 k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (h_step_39996 k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.aux_lem_31873, d.aux_lem_10265, d.aux_lem_26984, ?_,
    d.aux_lem_21134, d.aux_lem_16500⟩
  exact d.aux_lem_17444

theorem of_scheme_lem_257 (B : AuxNs2866.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      AuxNs491 k Y p (B k Y p))
    (h_step_26414 : schemeDef_118 B) (hopen : schemeDef_291 B)
    (h_step_16375 : schemeDef_259 B) (hsmooth : schemeDef_231 B) :
    auxDef_3075.{u} := by
  have aux_sym_4296 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact AuxNs2866.aux_sym_3232 B hopen k Y p i hi
  have H := of_scheme_lem_407 B aux_sym_4296 h_step_26414
  obtain ⟨R, h_step_39996⟩ : ∃ R : schemeDef_214.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        schemeDef_54 B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have h_step_4411 : schemeDef_281 R :=
    of_scheme_lem_108 B hsmooth R h_step_39996
  refine ⟨R, ?_, h_step_4411, aux_lem_23437 B hopen h_step_16375 R h_step_39996⟩
  refine (scheme_iff_lem_5 R).mpr ?_
  intro k _ _ X f _ _ _
  exact of_scheme_lem_264 B hres h_step_26414 R h_step_39996 h_step_4411 k X f

theorem of_scheme_lem_465 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_27617 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hAlg : AuxNs6718 A) (hw : schemeDef_197 A)
    (hex : schemeDef_191 A h_step_13798 h_step_27617 aux_sym_4595) (hcmp : schemeDef_123.{u})
    (h_step_40528 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      AuxNs491 k Y p (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex k Y p)) :
    auxDef_3075.{u} :=
  of_scheme_lem_257
    (auxDef_1544 A h_step_13798 h_step_27617 aux_sym_4595 hex) h_step_40528
    (aux_lem_28451 A hAlg hw h_step_13798 h_step_27617 aux_sym_4595 hex hcmp)
    (aux_lem_19927 A hAlg hw h_step_13798 h_step_27617 aux_sym_4595 hex hcmp)
    (aux_lem_19082 A hAlg hw h_step_13798 h_step_27617 aux_sym_4595 hex hcmp)
    (aux_lem_12281 A hAlg hw h_step_13798 h_step_27617 aux_sym_4595 hex hcmp)

end AuxNs6572

end
