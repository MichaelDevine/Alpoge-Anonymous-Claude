import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafSubmoduleEq3
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace AuxNs6572

private theorem ideal_eq_lem_26 {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem AuxNs5124.aux_lem_477 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def AuxNs5124.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) : W ⟶ X' :=
  (h.aux_lem_477 g hg).choose

theorem AuxNs5124.aux_eq_lem_187 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.aux_lem_477 g hg).choose_spec

end

theorem AuxNs5124.aux_eq_lem_64 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : AuxNs5008 (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.aux_eq_lem_244 hg ha hb

theorem AuxNs5124.comap_of_scheme_sheaf_lem_47 {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) (e : X ≅ Y) :
    AuxNs5124 (π ≫ e.hom) (I.comap e.inv) := by
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact h.1
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ e.inv) hg
    refine ⟨a, ?_, ?_⟩
    · show a ≫ π ≫ e.hom = g
      rw [← Category.assoc, ha, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro b hb
      have hb' : b ≫ π ≫ e.hom = g := hb
      refine hu b ?_
      show b ≫ π = g ≫ e.inv
      rw [← hb']
      simp

theorem AuxNs5124.comap_of_scheme_sheaf_lem {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) (f : U ⟶ X) [IsOpenImmersion f] :
    AuxNs5124 (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.comap_of_scheme_sheaf_lem_82 (pullback.fst π f)
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ f) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π f = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π f) ≫ π = g ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

private theorem scheme_exists_of_sheaf_lem_3 (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), AuxNs5124 π I := by
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Ideal R, schemeSheafIdealDef_3 J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [scheme_ideal_lem_2, ideal_eq_lem_26]
  refine ⟨schemeIdealDef_5 J, SchemePolyNs.schemeIdealRingHomDef J, ?_⟩
  rw [← aux_sym_5952]
  exact of_ideal_lem_72 J

theorem scheme_exists_of_sheaf_lem_6 (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), AuxNs5124 π I :=
  scheme_exists_of_sheaf_lem_3 (R : Type u) I

theorem scheme_exists_of_sheaf_lem (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), AuxNs5124 π I := by
  obtain ⟨Y, π, hπ⟩ := scheme_exists_of_sheaf_lem_6 Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.comap_of_scheme_sheaf_lem_47 X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem eq_of_scheme_lem_143 {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem mem_of_scheme_lem_36 {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem comap_of_scheme_sheaf_lem_23 {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : AuxNs5008 (I.comap z)) :
    AuxNs5008 (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.comap_of_scheme_sheaf_lem_82 u

private theorem eq_of_scheme_lem_472 (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem eq_of_scheme_lem_48 {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def schemeSheafComapDef_14 {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ AuxNs5008 (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), AuxNs5008 (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem eq_of_scheme_sheaf_lem_171 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : schemeSheafComapDef_14 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : AuxNs5008 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def schemeSheafComapDef_6 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : schemeSheafComapDef_14 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : AuxNs5008 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem eq_of_scheme_sheaf_lem_227 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : schemeSheafComapDef_14 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : AuxNs5008 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    schemeSheafComapDef_6 hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem of_scheme_sheaf_lem_41 {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : AuxNs5124 p (I.comap W.ι)) : schemeSheafComapDef_14 I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy h_step_52497
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact h_step_52497
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : AuxNs5008 ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have h_step_51704 : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have h_step_25969 : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, h_step_51704, hfac]
      exact (cancel_mono W.ι).mp h_step_25969

private theorem of_scheme_sheaf_lem_204 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : schemeSheafComapDef_14 I S z) (T : X.Opens) :
    schemeSheafComapDef_14 I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [eq_of_scheme_lem_143]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact mem_of_scheme_lem_36 (z ⁻¹ᵁ T) p
  · exact comap_of_scheme_sheaf_lem_23 I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← eq_of_scheme_lem_143, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have h_step_51704 : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact h_step_51704
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem scheme_comap_exists_of_sheaf_lem {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      AuxNs5124 p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact scheme_exists_of_sheaf_lem _ _

private noncomputable def schemeSheafDef_5 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (scheme_comap_exists_of_sheaf_lem I U).choose

private noncomputable def schemeSheafDef_24 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    schemeSheafDef_5 I U ⟶ (U : X.Opens).toScheme :=
  (scheme_comap_exists_of_sheaf_lem I U).choose_spec.choose

private theorem comap_of_scheme_sheaf_lem_11 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    AuxNs5124 (schemeSheafDef_24 I U) (I.comap (U : X.Opens).ι) :=
  (scheme_comap_exists_of_sheaf_lem I U).choose_spec.choose_spec

private noncomputable def auxDef_8499 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    schemeSheafDef_5 I U ⟶ X :=
  schemeSheafDef_24 I U ≫ (U : X.Opens).ι

private theorem of_scheme_sheaf_lem_217 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    schemeSheafComapDef_14 I (U : X.Opens) (auxDef_8499 I U) :=
  of_scheme_sheaf_lem_41 (comap_of_scheme_sheaf_lem_11 I U)

private noncomputable def schemeSheafDef_3 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (schemeSheafDef_5 I i).Opens :=
  (auxDef_8499 I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def schemeSheafDef_49 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (schemeSheafDef_3 I i j).toScheme ⟶ schemeSheafDef_5 I i :=
  (schemeSheafDef_3 I i j).ι

private theorem eq_of_scheme_sheaf_lem_374 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeSheafDef_49 I i j = (schemeSheafDef_3 I i j).ι := rfl

private theorem scheme_of_sheaf_lem_3 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (schemeSheafDef_49 I i j) := by
  rw [eq_of_scheme_sheaf_lem_374]
  infer_instance

private noncomputable def schemeSheafDef_2 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (schemeSheafDef_3 I i j).toScheme ⟶ X :=
  schemeSheafDef_49 I i j ≫ auxDef_8499 I i

private theorem eq_of_scheme_sheaf_lem_229 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeSheafDef_2 I i j = schemeSheafDef_49 I i j ≫ auxDef_8499 I i := rfl

private theorem of_scheme_sheaf_lem_161 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    schemeSheafComapDef_14 I ((i : X.Opens) ⊓ (j : X.Opens)) (schemeSheafDef_2 I i j) :=
  of_scheme_sheaf_lem_204 (of_scheme_sheaf_lem_217 I i) (j : X.Opens)

private theorem mem_of_scheme_sheaf_lem_18 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (schemeSheafDef_3 I i j).toScheme) :
    (schemeSheafDef_2 I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (of_scheme_sheaf_lem_161 I i j).1 (Set.mem_range_self p)

private theorem subset_of_scheme_sheaf_lem_35 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(schemeSheafDef_2 I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_18 I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_18 I i j p)).1⟩

private noncomputable def schemeSheafDef_48 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (schemeSheafDef_3 I i j).toScheme ⟶ (schemeSheafDef_3 I j i).toScheme :=
  schemeSheafComapDef_6 (of_scheme_sheaf_lem_161 I j i) (schemeSheafDef_2 I i j)
    (of_scheme_sheaf_lem_161 I i j).2.1 (subset_of_scheme_sheaf_lem_35 I i j)

private theorem eq_of_scheme_sheaf_lem_82 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeSheafDef_48 I i j ≫ schemeSheafDef_2 I j i = schemeSheafDef_2 I i j :=
  eq_of_scheme_sheaf_lem_227 _ _ _ _

private theorem of_scheme_sheaf_lem_219 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (schemeSheafDef_49 I i i) := by
  have := scheme_of_sheaf_lem_3 I i i
  have e2 : ((schemeSheafDef_3 I i i : (schemeSheafDef_5 I i).Opens) : Set (schemeSheafDef_5 I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (auxDef_8499 I i).base v ∈ (i : X.Opens)
    exact (of_scheme_sheaf_lem_217 I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(schemeSheafDef_49 I i i).base
      = Set.range ⇑(𝟙 (schemeSheafDef_5 I i) : schemeSheafDef_5 I i ⟶ schemeSheafDef_5 I i).base := by
    rw [eq_of_scheme_sheaf_lem_374, Scheme.Opens.range_ι, e2, eq_of_scheme_lem_472]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (schemeSheafDef_49 I i i) (𝟙 (schemeSheafDef_5 I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem eq_of_scheme_sheaf_lem_53 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    schemeSheafDef_48 I i i = 𝟙 ((schemeSheafDef_3 I i i).toScheme) := by
  have := scheme_of_sheaf_lem_3 I i i
  rw [← cancel_mono (schemeSheafDef_49 I i i)]
  refine eq_of_scheme_sheaf_lem_171 (of_scheme_sheaf_lem_217 I i) (schemeSheafDef_2 I i i)
    (of_scheme_sheaf_lem_161 I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_18 I i i p)).1
  · rw [Category.assoc, ← eq_of_scheme_sheaf_lem_229, eq_of_scheme_sheaf_lem_82]
  · rw [Category.id_comp, ← eq_of_scheme_sheaf_lem_229]

private noncomputable def schemeSheafDef_29 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ⟶ X :=
  pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_2 I i j

private theorem eq_of_scheme_sheaf_lem_311 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeSheafDef_29 I i j k
      = pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_2 I i j := rfl

private theorem comap_of_scheme_sheaf_lem_35 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    AuxNs5008 (I.comap (schemeSheafDef_29 I i j k)) := by
  have := scheme_of_sheaf_lem_3 I i j
  have := scheme_of_sheaf_lem_3 I i k
  have h : schemeSheafDef_29 I i j k
      = (pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_49 I i j)
        ≫ auxDef_8499 I i := by
    rw [eq_of_scheme_sheaf_lem_311, eq_of_scheme_sheaf_lem_229, Category.assoc]
  rw [h]
  exact comap_of_scheme_sheaf_lem_23 I _ (auxDef_8499 I i) (of_scheme_sheaf_lem_217 I i).2.1

private theorem mem_of_scheme_sheaf_lem_16 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k))) :
    (schemeSheafDef_29 I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [eq_of_scheme_sheaf_lem_311, eq_of_scheme_lem_143]
  exact (of_scheme_sheaf_lem_161 I i j).1 (Set.mem_range_self _)

private theorem mem_of_scheme_sheaf_lem_30 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k))) :
    (schemeSheafDef_29 I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : schemeSheafDef_29 I i j k
      = pullback.snd (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_2 I i k := by
    rw [eq_of_scheme_sheaf_lem_311, eq_of_scheme_sheaf_lem_229, eq_of_scheme_sheaf_lem_229, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, eq_of_scheme_lem_143]
  exact (of_scheme_sheaf_lem_161 I i k).1 (Set.mem_range_self _)

private theorem subset_of_scheme_sheaf_lem_25 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(schemeSheafDef_29 I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_16 I i j k p)).1

private theorem subset_of_scheme_sheaf_lem_33 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(schemeSheafDef_29 I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_16 I i j k p)).2

private theorem subset_of_scheme_sheaf_lem_21 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(schemeSheafDef_29 I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_16 I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (mem_of_scheme_sheaf_lem_30 I i j k p)).2⟩

private noncomputable def schemeSheafDef_47 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ⟶ (schemeSheafDef_3 I j k).toScheme :=
  schemeSheafComapDef_6 (of_scheme_sheaf_lem_161 I j k) (schemeSheafDef_29 I i j k)
    (comap_of_scheme_sheaf_lem_35 I i j k) (subset_of_scheme_sheaf_lem_21 I i j k)

private theorem eq_of_scheme_sheaf_lem_246 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeSheafDef_47 I i j k ≫ schemeSheafDef_2 I j k = schemeSheafDef_29 I i j k :=
  eq_of_scheme_sheaf_lem_227 _ _ _ _

private theorem eq_of_scheme_sheaf_lem_115 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeSheafDef_47 I i j k ≫ schemeSheafDef_49 I j k
      = (pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_48 I i j)
        ≫ schemeSheafDef_49 I j i := by
  refine eq_of_scheme_sheaf_lem_171 (of_scheme_sheaf_lem_217 I j) (schemeSheafDef_29 I i j k)
    (comap_of_scheme_sheaf_lem_35 I i j k) (subset_of_scheme_sheaf_lem_33 I i j k) ?_ ?_
  · rw [Category.assoc, ← eq_of_scheme_sheaf_lem_229, eq_of_scheme_sheaf_lem_246]
  · rw [Category.assoc, ← eq_of_scheme_sheaf_lem_229, Category.assoc, eq_of_scheme_sheaf_lem_82,
      eq_of_scheme_sheaf_lem_311]

private noncomputable def schemeSheafDef_56 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k)
      ⟶ pullback (schemeSheafDef_49 I j k) (schemeSheafDef_49 I j i) :=
  pullback.lift (schemeSheafDef_47 I i j k)
    (pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_48 I i j)
    (eq_of_scheme_sheaf_lem_115 I i j k)

private theorem eq_of_scheme_sheaf_lem_29 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeSheafDef_56 I i j k
      = pullback.lift (schemeSheafDef_47 I i j k)
          (pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_48 I i j)
          (eq_of_scheme_sheaf_lem_115 I i j k) := rfl

private theorem eq_of_scheme_sheaf_lem_12 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeSheafDef_56 I i j k ≫ pullback.snd (schemeSheafDef_49 I j k) (schemeSheafDef_49 I j i)
      = pullback.fst (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ≫ schemeSheafDef_48 I i j := by
  rw [eq_of_scheme_sheaf_lem_29]
  exact pullback.lift_snd _ _ _

private theorem eq_of_scheme_sheaf_lem_285 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeSheafDef_56 I i j k ≫ schemeSheafDef_29 I j k i
      = schemeSheafDef_29 I i j k := by
  rw [eq_of_scheme_sheaf_lem_311, eq_of_scheme_sheaf_lem_29, ← Category.assoc, pullback.lift_fst,
    eq_of_scheme_sheaf_lem_246]

private theorem eq_of_scheme_sheaf_lem_131 {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    schemeSheafDef_56 I i j k ≫ schemeSheafDef_56 I j k i ≫ schemeSheafDef_56 I k i j
      = 𝟙 (pullback (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k)) := by
  have := scheme_of_sheaf_lem_3 I i j
  have := scheme_of_sheaf_lem_3 I i k
  refine eq_of_scheme_lem_48 (schemeSheafDef_49 I i j) (schemeSheafDef_49 I i k) ?_
  refine eq_of_scheme_sheaf_lem_171 (of_scheme_sheaf_lem_217 I i) (schemeSheafDef_29 I i j k)
    (comap_of_scheme_sheaf_lem_35 I i j k) (subset_of_scheme_sheaf_lem_25 I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← eq_of_scheme_sheaf_lem_229, ← eq_of_scheme_sheaf_lem_311, eq_of_scheme_sheaf_lem_285,
      eq_of_scheme_sheaf_lem_285, eq_of_scheme_sheaf_lem_285]
  · simp only [Category.id_comp, Category.assoc]
    rw [← eq_of_scheme_sheaf_lem_229, ← eq_of_scheme_sheaf_lem_311]

private noncomputable def schemeSheafDef_41 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => schemeSheafDef_5 I i
      V := fun p => (schemeSheafDef_3 I p.1 p.2).toScheme
      f := fun i j => schemeSheafDef_49 I i j
      f_mono := fun i j => by
        have := scheme_of_sheaf_lem_3 I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := scheme_of_sheaf_lem_3 I i j
        have := scheme_of_sheaf_lem_3 I i k
        infer_instance
      f_id := fun i => of_scheme_sheaf_lem_219 I i
      t := fun i j => schemeSheafDef_48 I i j
      t_id := fun i => eq_of_scheme_sheaf_lem_53 I i
      t' := fun i j k => schemeSheafDef_56 I i j k
      t_fac := fun i j k => eq_of_scheme_sheaf_lem_12 I i j k
      cocycle := fun i j k => eq_of_scheme_sheaf_lem_131 I i j k }
  f_open := fun i j => scheme_of_sheaf_lem_3 I i j

private noncomputable def schemeSheafDef_27 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (schemeSheafDef_41 I).glued

private noncomputable def schemeSheafDef_23 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : schemeSheafDef_5 I i ⟶ schemeSheafDef_27 I :=
  (schemeSheafDef_41 I).ι i

private theorem scheme_of_sheaf_lem_4 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (schemeSheafDef_23 I i) :=
  (schemeSheafDef_41 I).ι_isOpenImmersion i

private theorem eq_of_scheme_sheaf_lem_69 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeSheafDef_48 I i j ≫ schemeSheafDef_49 I j i ≫ schemeSheafDef_23 I j
      = schemeSheafDef_49 I i j ≫ schemeSheafDef_23 I i :=
  (schemeSheafDef_41 I).glue_condition i j

private theorem eq_of_scheme_sheaf_lem_138 {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : schemeSheafDef_27 I) :
    ∃ (j : X.affineOpens) (y : schemeSheafDef_5 I j), (schemeSheafDef_23 I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (schemeSheafDef_41 I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem eq_of_scheme_sheaf_lem_89 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (schemeSheafDef_23 I x) (schemeSheafDef_23 I y) ≫ auxDef_8499 I x
      = pullback.snd (schemeSheafDef_23 I x) (schemeSheafDef_23 I y) ≫ auxDef_8499 I y := by
  obtain ⟨m, hm1, aux_sym_3668⟩ := PullbackCone.IsLimit.lift' ((schemeSheafDef_41 I).vPullbackConeIsLimit x y)
    (pullback.fst (schemeSheafDef_23 I x) (schemeSheafDef_23 I y))
    (pullback.snd (schemeSheafDef_23 I x) (schemeSheafDef_23 I y)) pullback.condition
  have e1 : m ≫ schemeSheafDef_49 I x y = pullback.fst (schemeSheafDef_23 I x) (schemeSheafDef_23 I y) := hm1
  have e2 : m ≫ (schemeSheafDef_48 I x y ≫ schemeSheafDef_49 I y x)
      = pullback.snd (schemeSheafDef_23 I x) (schemeSheafDef_23 I y) := aux_sym_3668
  have key : schemeSheafDef_49 I x y ≫ auxDef_8499 I x
      = (schemeSheafDef_48 I x y ≫ schemeSheafDef_49 I y x) ≫ auxDef_8499 I y := by
    rw [Category.assoc]
    exact (eq_of_scheme_sheaf_lem_82 I x y).symm
  have A : pullback.fst (schemeSheafDef_23 I x) (schemeSheafDef_23 I y) ≫ auxDef_8499 I x
      = m ≫ (schemeSheafDef_49 I x y ≫ auxDef_8499 I x) :=
    (congrArg (fun t => t ≫ auxDef_8499 I x) e1).symm.trans
      (Category.assoc m (schemeSheafDef_49 I x y) (auxDef_8499 I x))
  have B : pullback.snd (schemeSheafDef_23 I x) (schemeSheafDef_23 I y) ≫ auxDef_8499 I y
      = m ≫ ((schemeSheafDef_48 I x y ≫ schemeSheafDef_49 I y x) ≫ auxDef_8499 I y) :=
    (congrArg (fun t => t ≫ auxDef_8499 I y) e2).symm.trans
      (Category.assoc m (schemeSheafDef_48 I x y ≫ schemeSheafDef_49 I y x) (auxDef_8499 I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def schemeSheafDef_32 {X : Scheme.{u}} (I : X.IdealSheafData) :
    schemeSheafDef_27 I ⟶ X :=
  (schemeSheafDef_41 I).openCover.glueMorphisms (fun i => auxDef_8499 I i)
    (fun x y => eq_of_scheme_sheaf_lem_89 I x y)

private theorem eq_of_scheme_sheaf_lem_187 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : schemeSheafDef_23 I i ≫ schemeSheafDef_32 I = auxDef_8499 I i :=
  (schemeSheafDef_41 I).openCover.ι_glueMorphisms _ _ i

private theorem eq_of_scheme_sheaf_lem_343 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : schemeSheafDef_5 I i) :
    (schemeSheafDef_32 I).base ((schemeSheafDef_23 I i).base v) = (auxDef_8499 I i).base v := by
  rw [← eq_of_scheme_lem_143, eq_of_scheme_sheaf_lem_187]

private theorem mem_of_scheme_sheaf_lem_5 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : schemeSheafDef_27 I) (hp : (schemeSheafDef_32 I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(schemeSheafDef_23 I i).base := by
  obtain ⟨j, y, hy⟩ := eq_of_scheme_sheaf_lem_138 I p
  have h1 : (auxDef_8499 I j).base y ∈ (i : X.Opens) := by
    rw [← eq_of_scheme_sheaf_lem_343 I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(schemeSheafDef_49 I j i).base := by
    rw [eq_of_scheme_sheaf_lem_374, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, aux_sym_6589⟩ := h2
  have hcb : (schemeSheafDef_48 I j i ≫ schemeSheafDef_49 I i j ≫ schemeSheafDef_23 I i).base v
      = (schemeSheafDef_49 I j i ≫ schemeSheafDef_23 I j).base v := by
    rw [eq_of_scheme_sheaf_lem_69 I j i]
  rw [eq_of_scheme_lem_143, eq_of_scheme_lem_143, eq_of_scheme_lem_143] at hcb
  refine ⟨(schemeSheafDef_49 I i j).base ((schemeSheafDef_48 I j i).base v), ?_⟩
  rw [hcb, aux_sym_6589]
  exact hy

private theorem eq_of_scheme_sheaf_lem_198 {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : AuxNs5008 (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {aux_sym_3354 : P ⟶ schemeSheafDef_5 I x} {ay : P ⟶ schemeSheafDef_5 I y}
    (hax : aux_sym_3354 ≫ auxDef_8499 I x = q) (hay : ay ≫ auxDef_8499 I y = q) :
    aux_sym_3354 ≫ schemeSheafDef_23 I x = ay ≫ schemeSheafDef_23 I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : schemeSheafComapDef_6 (of_scheme_sheaf_lem_161 I x y) q hq hxy ≫ schemeSheafDef_2 I x y = q :=
    eq_of_scheme_sheaf_lem_227 _ _ _ _
  have e1 : aux_sym_3354 = schemeSheafComapDef_6 (of_scheme_sheaf_lem_161 I x y) q hq hxy ≫ schemeSheafDef_49 I x y := by
    refine eq_of_scheme_sheaf_lem_171 (of_scheme_sheaf_lem_217 I x) q hq hx hax ?_
    rw [Category.assoc, ← eq_of_scheme_sheaf_lem_229, hb1]
  have e2 : ay = (schemeSheafComapDef_6 (of_scheme_sheaf_lem_161 I x y) q hq hxy ≫ schemeSheafDef_48 I x y)
      ≫ schemeSheafDef_49 I y x := by
    refine eq_of_scheme_sheaf_lem_171 (of_scheme_sheaf_lem_217 I y) q hq hy hay ?_
    rw [Category.assoc, ← eq_of_scheme_sheaf_lem_229, Category.assoc, eq_of_scheme_sheaf_lem_82, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← eq_of_scheme_sheaf_lem_69 I x y]

private noncomputable def schemeDef_250 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def auxDef_12316 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (schemeDef_250 g i).toScheme ⟶ X :=
  (schemeDef_250 g i).ι ≫ g

private theorem eq_of_scheme_lem_23 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    auxDef_12316 g i = (schemeDef_250 g i).ι ≫ g := rfl

private theorem comap_of_scheme_sheaf_lem_52 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) (i : X.affineOpens) :
    AuxNs5008 (I.comap (auxDef_12316 g i)) :=
  comap_of_scheme_sheaf_lem_23 I _ g hg

private theorem subset_of_scheme_lem_11 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(auxDef_12316 g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [eq_of_scheme_lem_23, eq_of_scheme_lem_143]
  exact mem_of_scheme_lem_36 (schemeDef_250 g i) p

private noncomputable def aux_sym_4269 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) (i : X.affineOpens) :
    (schemeDef_250 g i).toScheme ⟶ schemeSheafDef_5 I i :=
  schemeSheafComapDef_6 (of_scheme_sheaf_lem_217 I i) (auxDef_12316 g i) (comap_of_scheme_sheaf_lem_52 I g hg i)
    (subset_of_scheme_lem_11 g i)

private theorem eq_of_scheme_sheaf_lem_236 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) (i : X.affineOpens) :
    aux_sym_4269 I g hg i ≫ auxDef_8499 I i = auxDef_12316 g i :=
  eq_of_scheme_sheaf_lem_227 _ _ _ _

private noncomputable def schemeDef_58 {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (schemeDef_250 g i).toScheme)
    (fun i => (schemeDef_250 g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.mem_of_scheme_lem_11 (g.base w)
      have hw : w ∈ Set.range ⇑(schemeDef_250 g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, aux_sym_6589⟩ := hw
      exact ⟨i, v, aux_sym_6589⟩)

private theorem eq_of_scheme_lem_201 {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (schemeDef_250 g i).ι ≫ a = (schemeDef_250 g i).ι ≫ b) : a = b := by
  refine (schemeDef_58 g).hom_ext a b (fun i => ?_)
  exact h i

private theorem eq_of_scheme_sheaf_lem_160 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ (aux_sym_4269 I g hg x ≫ schemeSheafDef_23 I x)
      = pullback.snd (schemeDef_250 g x).ι (schemeDef_250 g y).ι
        ≫ (aux_sym_4269 I g hg y ≫ schemeSheafDef_23 I y) := by
  have hxy : pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g x
      = pullback.snd (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g y := by
    rw [eq_of_scheme_lem_23, eq_of_scheme_lem_23, ← Category.assoc, ← Category.assoc, pullback.condition]
  have h_step_47782 : AuxNs5008 (I.comap
      (pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g x)) := by
    have h : pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g x
        = (pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ (schemeDef_250 g x).ι) ≫ g := by
      rw [eq_of_scheme_lem_23, Category.assoc]
    rw [h]
    exact comap_of_scheme_sheaf_lem_23 I _ g hg
  have hrx : Set.range ⇑(pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [eq_of_scheme_lem_143]
    exact subset_of_scheme_lem_11 g x (Set.mem_range_self _)
  have h_step_52497 : Set.range ⇑(pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [eq_of_scheme_lem_143]
    exact subset_of_scheme_lem_11 g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine eq_of_scheme_sheaf_lem_198 I x y
    (pullback.fst (schemeDef_250 g x).ι (schemeDef_250 g y).ι ≫ auxDef_12316 g x) h_step_47782 hrx h_step_52497 ?_ ?_
  · rw [Category.assoc, eq_of_scheme_sheaf_lem_236]
  · rw [Category.assoc, eq_of_scheme_sheaf_lem_236, hxy]

private noncomputable def schemeSheafComapDef_30 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) : W ⟶ schemeSheafDef_27 I :=
  (schemeDef_58 g).glueMorphisms (fun i => aux_sym_4269 I g hg i ≫ schemeSheafDef_23 I i)
    (fun x y => eq_of_scheme_sheaf_lem_160 I g hg x y)

private theorem eq_of_scheme_sheaf_lem_30 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) (i : X.affineOpens) :
    (schemeDef_250 g i).ι ≫ schemeSheafComapDef_30 I g hg = aux_sym_4269 I g hg i ≫ schemeSheafDef_23 I i :=
  (schemeDef_58 g).ι_glueMorphisms _ _ i

private theorem eq_of_scheme_sheaf_lem_256 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) : schemeSheafComapDef_30 I g hg ≫ schemeSheafDef_32 I = g := by
  refine eq_of_scheme_lem_201 g (schemeSheafComapDef_30 I g hg ≫ schemeSheafDef_32 I) g (fun i => ?_)
  rw [← Category.assoc, eq_of_scheme_sheaf_lem_30, Category.assoc, eq_of_scheme_sheaf_lem_187, eq_of_scheme_sheaf_lem_236,
    eq_of_scheme_lem_23]

private theorem eq_of_scheme_sheaf_lem_106 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : AuxNs5008 (I.comap g)) (b : W ⟶ schemeSheafDef_27 I)
    (hb : b ≫ schemeSheafDef_32 I = g) : b = schemeSheafComapDef_30 I g hg := by
  refine eq_of_scheme_lem_201 g b (schemeSheafComapDef_30 I g hg) (fun i => ?_)
  rw [eq_of_scheme_sheaf_lem_30]
  have hr : Set.range ⇑((schemeDef_250 g i).ι ≫ b).base ⊆ Set.range ⇑(schemeSheafDef_23 I i).base := by
    rintro _ ⟨p, rfl⟩
    refine mem_of_scheme_sheaf_lem_5 I i _ ?_
    rw [← eq_of_scheme_lem_143, Category.assoc, hb]
    exact subset_of_scheme_lem_11 g i (Set.mem_range_self p)
  have := scheme_of_sheaf_lem_4 I i
  have hc : IsOpenImmersion.lift (schemeSheafDef_23 I i) ((schemeDef_250 g i).ι ≫ b) hr ≫ schemeSheafDef_23 I i
      = (schemeDef_250 g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have aux_sym_514 : IsOpenImmersion.lift (schemeSheafDef_23 I i) ((schemeDef_250 g i).ι ≫ b) hr ≫ auxDef_8499 I i
      = auxDef_12316 g i := by
    rw [← eq_of_scheme_sheaf_lem_187 I i, ← Category.assoc, hc, Category.assoc, hb, eq_of_scheme_lem_23]
  have hc3 : IsOpenImmersion.lift (schemeSheafDef_23 I i) ((schemeDef_250 g i).ι ≫ b) hr
      = aux_sym_4269 I g hg i :=
    eq_of_scheme_sheaf_lem_171 (of_scheme_sheaf_lem_217 I i) (auxDef_12316 g i) (comap_of_scheme_sheaf_lem_52 I g hg i)
      (subset_of_scheme_lem_11 g i) aux_sym_514 (eq_of_scheme_sheaf_lem_236 I g hg i)
  rw [← hc, hc3]

private theorem of_scheme_sheaf_lem_51 {X : Scheme.{u}} (I : X.IdealSheafData) :
    AuxNs5124 (schemeSheafDef_32 I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (schemeSheafDef_23 I i) := fun i =>
      scheme_of_sheaf_lem_4 I i
    refine AuxNs5008.of_scheme_sheaf_lem_261 (I.comap (schemeSheafDef_32 I))
      (fun i => schemeSheafDef_5 I i) (fun i => schemeSheafDef_23 I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := eq_of_scheme_sheaf_lem_138 I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, eq_of_scheme_sheaf_lem_187]
      exact (of_scheme_sheaf_lem_217 I i).2.1
  · intro W g hg
    exact ⟨schemeSheafComapDef_30 I g hg, eq_of_scheme_sheaf_lem_256 I g hg,
      fun b hb => eq_of_scheme_sheaf_lem_106 I g hg b hb⟩

theorem scheme_exists_of_sheaf_lem_7 (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), AuxNs5124 π I :=
  ⟨schemeSheafDef_27 I, schemeSheafDef_32 I, of_scheme_sheaf_lem_51 I⟩

noncomputable section

noncomputable def AuxNs4921 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (scheme_exists_of_sheaf_lem_7 X I).choose

noncomputable def AuxNs4921.proj {X : Scheme.{u}} (I : X.IdealSheafData) : AuxNs4921 I ⟶ X :=
  (scheme_exists_of_sheaf_lem_7 X I).choose_spec.choose

end

theorem AuxNs4921.of_scheme_sheaf_lem_57 {X : Scheme.{u}} (I : X.IdealSheafData) :
    AuxNs5124 (AuxNs4921.proj I) I :=
  (scheme_exists_of_sheaf_lem_7 X I).choose_spec.choose_spec

end AuxNs6572
