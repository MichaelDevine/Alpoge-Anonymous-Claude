import Proofs.Scheme.SchemeSheafIdeal

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109

theorem mem_of_scheme_lem_26 {X : Scheme.{0}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem of_scheme_sheaf_lem_194 {X : Scheme.{0}} (I : X.IdealSheafData) {x : X}
    {U V : X.affineOpens} (hUV : U ≤ V) (hx : x ∈ U.1) (hxV : x ∈ V.1) :
    (I.ideal V).map (X.presheaf.germ V.1 x hxV).hom =
      (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  rw [← I.map_ideal' (homOfLE (show U.1 ≤ V.1 from hUV)).op, Ideal.map_map,
    ← CommRingCat.hom_comp, X.presheaf.germ_res]

theorem eq_of_scheme_sheaf_lem_296 {X : Scheme.{0}} (I : X.IdealSheafData) {x : X} (U : X.affineOpens)
    (hx : x ∈ U.1) : sheafIdealDef I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  apply le_antisymm
  · rw [sheafIdealDef, Ideal.span_le]
    rintro _ ⟨V, hxV, a, ha, rfl⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hxV⟩
    have hWV : X.affineBasicOpen g ≤ V := X.affineBasicOpen_le g
    have hWU : X.affineBasicOpen g ≤ U := by
      change X.basicOpen g ≤ U.1
      rw [← hfg]
      exact X.basicOpen_le f
    have hxW : x ∈ (X.affineBasicOpen g).1 := by
      change x ∈ X.basicOpen g
      rw [← hfg]
      exact hxf
    rw [of_scheme_sheaf_lem_194 I hWU hxW hx, ← of_scheme_sheaf_lem_194 I hWV hxW hxV]
    exact Ideal.mem_map_of_mem _ ha
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.subset_span ⟨U, hx, a, ha, rfl⟩

theorem le_of_scheme_lem_17 {X Y : Scheme.{0}} (f : X ⟶ Y) :
    X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ :=
  X.presheaf.map_id _

theorem le_of_scheme_lem_61 {X : Scheme.{0}} :
    X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ :=
  X.presheaf.map_id _

theorem comap_of_scheme_sheaf_lem_8 {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Y.IdealSheafData) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  apply le_antisymm
  · have hle : I.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        ((I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
        Scheme.IdealSheafData.ofIdealTop_ideal, le_of_scheme_lem_17]
      intro a ha
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem f.appTop.hom ha)
    refine (hle ⟨⊤, isAffineOpen_top X⟩).trans ?_
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, le_of_scheme_lem_61]
    exact Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ha
  · have hle := Scheme.IdealSheafData.le_map_comap I f ⟨⊤, isAffineOpen_top Y⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hle
    exact Ideal.map_le_of_le_comap hle

theorem comap_eq_of_scheme_sheaf_lem_54 {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Y.IdealSheafData) (x : X) :
    sheafIdealDef (I.comap f) x = (sheafIdealDef I (f x)).map (f.stalkMap x).hom := by
  rw [eq_of_scheme_sheaf_lem_296 _ ⟨⊤, isAffineOpen_top X⟩ (show x ∈ (⊤ : X.Opens) from trivial),
    eq_of_scheme_sheaf_lem_296 _ ⟨⊤, isAffineOpen_top Y⟩ (show f x ∈ (⊤ : Y.Opens) from trivial),
    comap_of_scheme_sheaf_lem_8, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap]
  rfl

theorem comap_eq_of_ideal_lem_2 {R S : CommRingCat.{0}} (e : R ≅ S) (J : Ideal R) :
    J.comap e.inv.hom = J.map e.hom.hom :=
  Ideal.comap_symm e.commRingCatIsoToRingEquiv

theorem comap_eq_of_scheme_sheaf_lem_2 {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (x : X) :
    sheafIdealDef (I.comap f) x = (sheafIdealDef I (f x)).map (f.stalkMap x).hom := by
  obtain ⟨U, hx⟩ := mem_of_scheme_lem_26 x
  have hU : IsAffineOpen U.1 := U.2
  have hfx : f x ∈ f ''ᵁ U.1 := (Scheme.Hom.apply_mem_image_iff f).mpr hx
  rw [eq_of_scheme_sheaf_lem_296 _ U hx, eq_of_scheme_sheaf_lem_296 _ ⟨f ''ᵁ U.1, hU.image_of_isOpenImmersion f⟩ hfx,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, comap_eq_of_ideal_lem_2, Ideal.map_map,
    Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap,
    Scheme.Hom.appIso_hom, Category.assoc, X.presheaf.germ_res]

theorem eq_of_ideal_lem_98 {R S : CommRingCat.{0}} (φ : R ⟶ S) [IsIso φ] {J K : Ideal R}
    (h : J.map φ.hom = K.map φ.hom) : J = K := by
  have := congrArg (Ideal.map (inv φ).hom) h
  simpa [Ideal.map_map, ← CommRingCat.hom_comp] using this

theorem eq_of_scheme_sheaf_lem_362 {X Y : Scheme.{0}} (I : Y.IdealSheafData) (x : X) (g h : X ⟶ Y)
    (hgh : g = h) :
    (sheafIdealDef I (g x)).map (g.stalkMap x).hom = (sheafIdealDef I (h x)).map (h.stalkMap x).hom := by
  subst hgh
  rfl

theorem comap_of_scheme_sheaf_lem_79 {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData) (x : X) :
    sheafIdealDef (I.comap f) x = (sheafIdealDef I (f.base x)).map (f.stalkMap x).hom := by
  obtain ⟨V, hfx⟩ := mem_of_scheme_lem_26 (f.base x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((f ⁻¹ᵁ V.1 : X.Opens) : Set X) from hfx) (f ⁻¹ᵁ V.1).2
  have e : U ≤ f ⁻¹ᵁ V.1 := hUV
  have : IsAffine U := hU
  have : IsAffine V.1 := V.2
  obtain ⟨x', rfl⟩ : ∃ x' : ((U : X.Opens) : Scheme.{0}), Scheme.Opens.ι U x' = x :=
    ⟨⟨x, hxU⟩, rfl⟩
  have h1 := comap_eq_of_scheme_sheaf_lem_2 (Scheme.Opens.ι U) (I.comap f) x'
  have h3 := comap_eq_of_scheme_sheaf_lem_54 (f.resLE V.1 U e) (I.comap (Scheme.Opens.ι V.1)) x'
  have h4 := comap_eq_of_scheme_sheaf_lem_2 (Scheme.Opens.ι V.1) I
    (f.resLE V.1 U e x')
  have e2 : (I.comap (Scheme.Opens.ι V.1)).comap (f.resLE V.1 U e) =
      (I.comap f).comap (Scheme.Opens.ι U) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Scheme.Hom.resLE_comp_ι]
  rw [h4, Ideal.map_map, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp, e2] at h3
  have h5 := h1.symm.trans (h3.trans (eq_of_scheme_sheaf_lem_362 I x' _ _
    (Scheme.Hom.resLE_comp_ι f e)))
  rw [Scheme.Hom.stalkMap_comp] at h5
  exact eq_of_ideal_lem_98 _ (h5.trans (Ideal.map_map
    (Scheme.Hom.stalkMap f (Scheme.Opens.ι U x')).hom
    (Scheme.Hom.stalkMap (Scheme.Opens.ι U) x').hom).symm)

theorem eq_of_scheme_sheaf_lem_270 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) :
    sheafIdealDef I.radical x = (sheafIdealDef I x).radical := by
  obtain ⟨U, hx⟩ := mem_of_scheme_lem_26 x
  have hU : IsAffineOpen U.1 := U.2
  rw [eq_of_scheme_sheaf_lem_296 _ U hx, eq_of_scheme_sheaf_lem_296 _ U hx, Scheme.IdealSheafData.radical_ideal]
  let := X.presheaf.algebra_section_stalk (U := U.1) ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.map_radical (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U)

theorem sheaf_eq_lem_7 {X : Scheme.{0}} (x : X) : sheafIdealDef (⊥ : X.IdealSheafData) x = ⊥ := by
  obtain ⟨U, hx⟩ := mem_of_scheme_lem_26 x
  rw [eq_of_scheme_sheaf_lem_296 _ U hx]
  exact Ideal.map_bot

theorem comap_eq_of_scheme_sheaf_lem_202 {X X' : Scheme.{0}} (f : X' ⟶ X) (J : X.IdealSheafData) :
    AuxNs6572.schemeSheafDef_13 f J.support = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap]
  rfl

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109
