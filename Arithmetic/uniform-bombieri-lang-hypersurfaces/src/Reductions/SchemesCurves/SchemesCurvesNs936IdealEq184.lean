import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SumExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemesCurvesNs936

private theorem ideal_eq_lem_184 {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem SchemesCurvesNs742.convex_measure_prop_lem_20 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def SchemesCurvesNs742.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) : W ⟶ X' :=
  (h.convex_measure_prop_lem_20 g hg).choose

theorem SchemesCurvesNs742.closed_eq_of_scheme_lem {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.convex_measure_prop_lem_20 g hg).choose_spec

end

theorem SchemesCurvesNs742.convex_measure_eq_lem_44 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : SchemesCurvesNs714 (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.inj_eq_of_mvpoly_poly_lem hg ha hb

theorem SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_250 {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) (e : X ≅ Y) :
    SchemesCurvesNs742 (π ≫ e.hom) (I.comap e.inv) := by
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

theorem SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_8 {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) (f : U ⟶ X) [IsOpenImmersion f] :
    SchemesCurvesNs742 (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.schemes_curves_prop_of_ideal_scheme_lem_424 (pullback.fst π f)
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

private theorem scheme_exists_of_ideal_lem_8 (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), SchemesCurvesNs742 π I := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Ideal R, idealSchemeIdealDef_16 J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [ideal_scheme_eq_lem_56, ideal_eq_lem_184]
  refine ⟨idealSchemeIdealDef_6 J, SchemesCurvesNs310.idealDef_60 J, ?_⟩
  rw [← matrix_eq_zero_lem_168]
  exact schemes_curves_prop_of_ideal_lem_200 J

theorem scheme_exists_of_ideal_lem_18 (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), SchemesCurvesNs742 π I :=
  scheme_exists_of_ideal_lem_8 (R : Type u) I

theorem scheme_exists_of_ideal_lem_2 (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), SchemesCurvesNs742 π I := by
  obtain ⟨Y, π, hπ⟩ := scheme_exists_of_ideal_lem_18 Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.schemes_curves_prop_of_ideal_scheme_lem_250 X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem schemes_curves_eq_of_scheme_lem_304 {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem schemes_curves_mem_of_scheme_lem_42 {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem schemes_curves_prop_of_ideal_scheme_lem_100 {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : SchemesCurvesNs714 (I.comap z)) :
    SchemesCurvesNs714 (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.schemes_curves_prop_of_ideal_scheme_lem_424 u

private theorem schemes_curves_eq_of_scheme_lem_1056 (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem schemes_curves_eq_of_scheme_lem_96 {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def IsIdealSchemePropPred6 {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ SchemesCurvesNs714 (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), SchemesCurvesNs714 (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem schemes_curves_eq_of_ideal_scheme_lem_512 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsIdealSchemePropPred6 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : SchemesCurvesNs714 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def idealSchemeDef_28 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsIdealSchemePropPred6 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : SchemesCurvesNs714 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem schemes_curves_eq_of_ideal_scheme_lem_662 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsIdealSchemePropPred6 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : SchemesCurvesNs714 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    idealSchemeDef_28 hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem schemes_curves_prop_of_ideal_scheme_lem_74 {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : SchemesCurvesNs742 p (I.comap W.ι)) : IsIdealSchemePropPred6 I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy h_step_hyp_59334
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact h_step_hyp_59334
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : SchemesCurvesNs714 ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have h_ne_zero_hyp_1932 : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have h_eq_hyp_4504 : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, h_ne_zero_hyp_1932, hfac]
      exact (cancel_mono W.ι).mp h_eq_hyp_4504

private theorem schemes_curves_prop_of_ideal_scheme_lem_422 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsIdealSchemePropPred6 I S z) (T : X.Opens) :
    IsIdealSchemePropPred6 I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [schemes_curves_eq_of_scheme_lem_304]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact schemes_curves_mem_of_scheme_lem_42 (z ⁻¹ᵁ T) p
  · exact schemes_curves_prop_of_ideal_scheme_lem_100 I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← schemes_curves_eq_of_scheme_lem_304, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have h_ne_zero_hyp_1932 : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact h_ne_zero_hyp_1932
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem scheme_exists_of_ideal_lem {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      SchemesCurvesNs742 p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact scheme_exists_of_ideal_lem_2 _ _

private noncomputable def schemeIdealSchemeDef_2 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (scheme_exists_of_ideal_lem I U).choose

private noncomputable def schemeIdealSchemeDef_8 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    schemeIdealSchemeDef_2 I U ⟶ (U : X.Opens).toScheme :=
  (scheme_exists_of_ideal_lem I U).choose_spec.choose

private theorem schemes_curves_prop_of_ideal_scheme_lem_44 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    SchemesCurvesNs742 (schemeIdealSchemeDef_8 I U) (I.comap (U : X.Opens).ι) :=
  (scheme_exists_of_ideal_lem I U).choose_spec.choose_spec

private noncomputable def idealDef_196 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    schemeIdealSchemeDef_2 I U ⟶ X :=
  schemeIdealSchemeDef_8 I U ≫ (U : X.Opens).ι

private theorem schemes_curves_prop_of_ideal_scheme_lem_444 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    IsIdealSchemePropPred6 I (U : X.Opens) (idealDef_196 I U) :=
  schemes_curves_prop_of_ideal_scheme_lem_74 (schemes_curves_prop_of_ideal_scheme_lem_44 I U)

private noncomputable def idealSchemeDef {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (schemeIdealSchemeDef_2 I i).Opens :=
  (idealDef_196 I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def schemeIdealSchemeDef_18 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (idealSchemeDef I i j).toScheme ⟶ schemeIdealSchemeDef_2 I i :=
  (idealSchemeDef I i j).ι

private theorem schemes_curves_eq_of_ideal_scheme_lem_1098 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeIdealSchemeDef_18 I i j = (idealSchemeDef I i j).ι := rfl

private theorem schemes_curves_prop_of_ideal_scheme_lem_328 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (schemeIdealSchemeDef_18 I i j) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_1098]
  infer_instance

private noncomputable def schemeIdealSchemeDef {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (idealSchemeDef I i j).toScheme ⟶ X :=
  schemeIdealSchemeDef_18 I i j ≫ idealDef_196 I i

private theorem schemes_curves_eq_of_ideal_scheme_lem_668 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeIdealSchemeDef I i j = schemeIdealSchemeDef_18 I i j ≫ idealDef_196 I i := rfl

private theorem schemes_curves_prop_of_ideal_scheme_lem_322 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    IsIdealSchemePropPred6 I ((i : X.Opens) ⊓ (j : X.Opens)) (schemeIdealSchemeDef I i j) :=
  schemes_curves_prop_of_ideal_scheme_lem_422 (schemes_curves_prop_of_ideal_scheme_lem_444 I i) (j : X.Opens)

private theorem schemes_curves_mem_of_ideal_scheme_lem_26 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (idealSchemeDef I i j).toScheme) :
    (schemeIdealSchemeDef I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (schemes_curves_prop_of_ideal_scheme_lem_322 I i j).1 (Set.mem_range_self p)

private theorem schemes_curves_subset_of_ideal_scheme_lem_26 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(schemeIdealSchemeDef I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_26 I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_26 I i j p)).1⟩

private noncomputable def schemeIdealSchemeDef_14 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (idealSchemeDef I i j).toScheme ⟶ (idealSchemeDef I j i).toScheme :=
  idealSchemeDef_28 (schemes_curves_prop_of_ideal_scheme_lem_322 I j i) (schemeIdealSchemeDef I i j)
    (schemes_curves_prop_of_ideal_scheme_lem_322 I i j).2.1 (schemes_curves_subset_of_ideal_scheme_lem_26 I i j)

private theorem schemes_curves_eq_of_ideal_scheme_lem_244 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeIdealSchemeDef_14 I i j ≫ schemeIdealSchemeDef I j i = schemeIdealSchemeDef I i j :=
  schemes_curves_eq_of_ideal_scheme_lem_662 _ _ _ _

private theorem schemes_curves_prop_of_ideal_scheme_lem_450 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (schemeIdealSchemeDef_18 I i i) := by
  have := schemes_curves_prop_of_ideal_scheme_lem_328 I i i
  have e2 : ((idealSchemeDef I i i : (schemeIdealSchemeDef_2 I i).Opens) : Set (schemeIdealSchemeDef_2 I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (idealDef_196 I i).base v ∈ (i : X.Opens)
    exact (schemes_curves_prop_of_ideal_scheme_lem_444 I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(schemeIdealSchemeDef_18 I i i).base
      = Set.range ⇑(𝟙 (schemeIdealSchemeDef_2 I i) : schemeIdealSchemeDef_2 I i ⟶ schemeIdealSchemeDef_2 I i).base := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_1098, Scheme.Opens.range_ι, e2, schemes_curves_eq_of_scheme_lem_1056]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (schemeIdealSchemeDef_18 I i i) (𝟙 (schemeIdealSchemeDef_2 I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem scheme_eq_of_ideal_lem_8 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    schemeIdealSchemeDef_14 I i i = 𝟙 ((idealSchemeDef I i i).toScheme) := by
  have := schemes_curves_prop_of_ideal_scheme_lem_328 I i i
  rw [← cancel_mono (schemeIdealSchemeDef_18 I i i)]
  refine schemes_curves_eq_of_ideal_scheme_lem_512 (schemes_curves_prop_of_ideal_scheme_lem_444 I i) (schemeIdealSchemeDef I i i)
    (schemes_curves_prop_of_ideal_scheme_lem_322 I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_26 I i i p)).1
  · rw [Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_668, schemes_curves_eq_of_ideal_scheme_lem_244]
  · rw [Category.id_comp, ← schemes_curves_eq_of_ideal_scheme_lem_668]

private noncomputable def idealSchemeDef_42 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ⟶ X :=
  pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef I i j

private theorem schemes_curves_eq_of_ideal_scheme_lem_902 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    idealSchemeDef_42 I i j k
      = pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef I i j := rfl

private theorem schemes_curves_prop_of_ideal_scheme_lem_176 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    SchemesCurvesNs714 (I.comap (idealSchemeDef_42 I i j k)) := by
  have := schemes_curves_prop_of_ideal_scheme_lem_328 I i j
  have := schemes_curves_prop_of_ideal_scheme_lem_328 I i k
  have h : idealSchemeDef_42 I i j k
      = (pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef_18 I i j)
        ≫ idealDef_196 I i := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_902, schemes_curves_eq_of_ideal_scheme_lem_668, Category.assoc]
  rw [h]
  exact schemes_curves_prop_of_ideal_scheme_lem_100 I _ (idealDef_196 I i) (schemes_curves_prop_of_ideal_scheme_lem_444 I i).2.1

private theorem schemes_curves_mem_of_ideal_scheme_lem_22 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k))) :
    (idealSchemeDef_42 I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_902, schemes_curves_eq_of_scheme_lem_304]
  exact (schemes_curves_prop_of_ideal_scheme_lem_322 I i j).1 (Set.mem_range_self _)

private theorem schemes_curves_mem_of_ideal_scheme_lem_54 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k))) :
    (idealSchemeDef_42 I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : idealSchemeDef_42 I i j k
      = pullback.snd (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef I i k := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_902, schemes_curves_eq_of_ideal_scheme_lem_668, schemes_curves_eq_of_ideal_scheme_lem_668, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, schemes_curves_eq_of_scheme_lem_304]
  exact (schemes_curves_prop_of_ideal_scheme_lem_322 I i k).1 (Set.mem_range_self _)

private theorem schemes_curves_subset_of_ideal_scheme_lem_20 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(idealSchemeDef_42 I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_22 I i j k p)).1

private theorem schemes_curves_subset_of_ideal_scheme_lem_24 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(idealSchemeDef_42 I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_22 I i j k p)).2

private theorem schemes_curves_subset_of_ideal_scheme_lem_14 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(idealSchemeDef_42 I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_22 I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (schemes_curves_mem_of_ideal_scheme_lem_54 I i j k p)).2⟩

private noncomputable def schemeIdealSchemeDef_12 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ⟶ (idealSchemeDef I j k).toScheme :=
  idealSchemeDef_28 (schemes_curves_prop_of_ideal_scheme_lem_322 I j k) (idealSchemeDef_42 I i j k)
    (schemes_curves_prop_of_ideal_scheme_lem_176 I i j k) (schemes_curves_subset_of_ideal_scheme_lem_14 I i j k)

private theorem schemes_curves_eq_of_ideal_scheme_lem_716 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeIdealSchemeDef_12 I i j k ≫ schemeIdealSchemeDef I j k = idealSchemeDef_42 I i j k :=
  schemes_curves_eq_of_ideal_scheme_lem_662 _ _ _ _

private theorem schemes_curves_eq_of_ideal_scheme_lem_336 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    schemeIdealSchemeDef_12 I i j k ≫ schemeIdealSchemeDef_18 I j k
      = (pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef_14 I i j)
        ≫ schemeIdealSchemeDef_18 I j i := by
  refine schemes_curves_eq_of_ideal_scheme_lem_512 (schemes_curves_prop_of_ideal_scheme_lem_444 I j) (idealSchemeDef_42 I i j k)
    (schemes_curves_prop_of_ideal_scheme_lem_176 I i j k) (schemes_curves_subset_of_ideal_scheme_lem_24 I i j k) ?_ ?_
  · rw [Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_668, schemes_curves_eq_of_ideal_scheme_lem_716]
  · rw [Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_668, Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_244,
      schemes_curves_eq_of_ideal_scheme_lem_902]

private noncomputable def idealSchemeDef_68 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k)
      ⟶ pullback (schemeIdealSchemeDef_18 I j k) (schemeIdealSchemeDef_18 I j i) :=
  pullback.lift (schemeIdealSchemeDef_12 I i j k)
    (pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef_14 I i j)
    (schemes_curves_eq_of_ideal_scheme_lem_336 I i j k)

private theorem schemes_curves_eq_of_ideal_scheme_lem_96 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    idealSchemeDef_68 I i j k
      = pullback.lift (schemeIdealSchemeDef_12 I i j k)
          (pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef_14 I i j)
          (schemes_curves_eq_of_ideal_scheme_lem_336 I i j k) := rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_30 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    idealSchemeDef_68 I i j k ≫ pullback.snd (schemeIdealSchemeDef_18 I j k) (schemeIdealSchemeDef_18 I j i)
      = pullback.fst (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ≫ schemeIdealSchemeDef_14 I i j := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_96]
  exact pullback.lift_snd _ _ _

private theorem schemes_curves_eq_of_ideal_scheme_lem_824 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    idealSchemeDef_68 I i j k ≫ idealSchemeDef_42 I j k i
      = idealSchemeDef_42 I i j k := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_902, schemes_curves_eq_of_ideal_scheme_lem_96, ← Category.assoc, pullback.lift_fst,
    schemes_curves_eq_of_ideal_scheme_lem_716]

private theorem schemes_curves_eq_of_ideal_scheme_lem_394 {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    idealSchemeDef_68 I i j k ≫ idealSchemeDef_68 I j k i ≫ idealSchemeDef_68 I k i j
      = 𝟙 (pullback (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k)) := by
  have := schemes_curves_prop_of_ideal_scheme_lem_328 I i j
  have := schemes_curves_prop_of_ideal_scheme_lem_328 I i k
  refine schemes_curves_eq_of_scheme_lem_96 (schemeIdealSchemeDef_18 I i j) (schemeIdealSchemeDef_18 I i k) ?_
  refine schemes_curves_eq_of_ideal_scheme_lem_512 (schemes_curves_prop_of_ideal_scheme_lem_444 I i) (idealSchemeDef_42 I i j k)
    (schemes_curves_prop_of_ideal_scheme_lem_176 I i j k) (schemes_curves_subset_of_ideal_scheme_lem_20 I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← schemes_curves_eq_of_ideal_scheme_lem_668, ← schemes_curves_eq_of_ideal_scheme_lem_902, schemes_curves_eq_of_ideal_scheme_lem_824,
      schemes_curves_eq_of_ideal_scheme_lem_824, schemes_curves_eq_of_ideal_scheme_lem_824]
  · simp only [Category.id_comp, Category.assoc]
    rw [← schemes_curves_eq_of_ideal_scheme_lem_668, ← schemes_curves_eq_of_ideal_scheme_lem_902]

private noncomputable def schemeIdealSchemeDef_10 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => schemeIdealSchemeDef_2 I i
      V := fun p => (idealSchemeDef I p.1 p.2).toScheme
      f := fun i j => schemeIdealSchemeDef_18 I i j
      f_mono := fun i j => by
        have := schemes_curves_prop_of_ideal_scheme_lem_328 I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := schemes_curves_prop_of_ideal_scheme_lem_328 I i j
        have := schemes_curves_prop_of_ideal_scheme_lem_328 I i k
        infer_instance
      f_id := fun i => schemes_curves_prop_of_ideal_scheme_lem_450 I i
      t := fun i j => schemeIdealSchemeDef_14 I i j
      t_id := fun i => scheme_eq_of_ideal_lem_8 I i
      t' := fun i j k => idealSchemeDef_68 I i j k
      t_fac := fun i j k => schemes_curves_eq_of_ideal_scheme_lem_30 I i j k
      cocycle := fun i j k => schemes_curves_eq_of_ideal_scheme_lem_394 I i j k }
  f_open := fun i j => schemes_curves_prop_of_ideal_scheme_lem_328 I i j

private noncomputable def idealSchemeIdealDef_2 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (schemeIdealSchemeDef_10 I).glued

private noncomputable def idealSchemeDef_36 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : schemeIdealSchemeDef_2 I i ⟶ idealSchemeIdealDef_2 I :=
  (schemeIdealSchemeDef_10 I).ι i

private theorem schemes_curves_prop_of_ideal_scheme_lem_496 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (idealSchemeDef_36 I i) :=
  (schemeIdealSchemeDef_10 I).ι_isOpenImmersion i

private theorem schemes_curves_eq_of_ideal_scheme_lem_198 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    schemeIdealSchemeDef_14 I i j ≫ schemeIdealSchemeDef_18 I j i ≫ idealSchemeDef_36 I j
      = schemeIdealSchemeDef_18 I i j ≫ idealSchemeDef_36 I i :=
  (schemeIdealSchemeDef_10 I).glue_condition i j

private theorem schemes_curves_exists_of_ideal_scheme_lem_6 {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : idealSchemeIdealDef_2 I) :
    ∃ (j : X.affineOpens) (y : schemeIdealSchemeDef_2 I j), (idealSchemeDef_36 I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (schemeIdealSchemeDef_10 I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_260 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (idealSchemeDef_36 I x) (idealSchemeDef_36 I y) ≫ idealDef_196 I x
      = pullback.snd (idealSchemeDef_36 I x) (idealSchemeDef_36 I y) ≫ idealDef_196 I y := by
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := PullbackCone.IsLimit.lift' ((schemeIdealSchemeDef_10 I).vPullbackConeIsLimit x y)
    (pullback.fst (idealSchemeDef_36 I x) (idealSchemeDef_36 I y))
    (pullback.snd (idealSchemeDef_36 I x) (idealSchemeDef_36 I y)) pullback.condition
  have e1 : m ≫ schemeIdealSchemeDef_18 I x y = pullback.fst (idealSchemeDef_36 I x) (idealSchemeDef_36 I y) := hm1
  have e2 : m ≫ (schemeIdealSchemeDef_14 I x y ≫ schemeIdealSchemeDef_18 I y x)
      = pullback.snd (idealSchemeDef_36 I x) (idealSchemeDef_36 I y) := matrix_linear_eq_zero_lem_508
  have key : schemeIdealSchemeDef_18 I x y ≫ idealDef_196 I x
      = (schemeIdealSchemeDef_14 I x y ≫ schemeIdealSchemeDef_18 I y x) ≫ idealDef_196 I y := by
    rw [Category.assoc]
    exact (schemes_curves_eq_of_ideal_scheme_lem_244 I x y).symm
  have A : pullback.fst (idealSchemeDef_36 I x) (idealSchemeDef_36 I y) ≫ idealDef_196 I x
      = m ≫ (schemeIdealSchemeDef_18 I x y ≫ idealDef_196 I x) :=
    (congrArg (fun t => t ≫ idealDef_196 I x) e1).symm.trans
      (Category.assoc m (schemeIdealSchemeDef_18 I x y) (idealDef_196 I x))
  have B : pullback.snd (idealSchemeDef_36 I x) (idealSchemeDef_36 I y) ≫ idealDef_196 I y
      = m ≫ ((schemeIdealSchemeDef_14 I x y ≫ schemeIdealSchemeDef_18 I y x) ≫ idealDef_196 I y) :=
    (congrArg (fun t => t ≫ idealDef_196 I y) e2).symm.trans
      (Category.assoc m (schemeIdealSchemeDef_14 I x y ≫ schemeIdealSchemeDef_18 I y x) (idealDef_196 I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def idealSchemeDef_46 {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealSchemeIdealDef_2 I ⟶ X :=
  (schemeIdealSchemeDef_10 I).openCover.glueMorphisms (fun i => idealDef_196 I i)
    (fun x y => schemes_curves_eq_of_ideal_scheme_lem_260 I x y)

private theorem schemes_curves_eq_of_ideal_scheme_lem_548 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : idealSchemeDef_36 I i ≫ idealSchemeDef_46 I = idealDef_196 I i :=
  (schemeIdealSchemeDef_10 I).openCover.ι_glueMorphisms _ _ i

private theorem schemes_curves_eq_of_ideal_scheme_lem_994 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : schemeIdealSchemeDef_2 I i) :
    (idealSchemeDef_46 I).base ((idealSchemeDef_36 I i).base v) = (idealDef_196 I i).base v := by
  rw [← schemes_curves_eq_of_scheme_lem_304, schemes_curves_eq_of_ideal_scheme_lem_548]

private theorem schemes_curves_mem_of_ideal_scheme_lem_6 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : idealSchemeIdealDef_2 I) (hp : (idealSchemeDef_46 I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(idealSchemeDef_36 I i).base := by
  obtain ⟨j, y, hy⟩ := schemes_curves_exists_of_ideal_scheme_lem_6 I p
  have h1 : (idealDef_196 I j).base y ∈ (i : X.Opens) := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_994 I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(schemeIdealSchemeDef_18 I j i).base := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_1098, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h2
  have hcb : (schemeIdealSchemeDef_14 I j i ≫ schemeIdealSchemeDef_18 I i j ≫ idealSchemeDef_36 I i).base v
      = (schemeIdealSchemeDef_18 I j i ≫ idealSchemeDef_36 I j).base v := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_198 I j i]
  rw [schemes_curves_eq_of_scheme_lem_304, schemes_curves_eq_of_scheme_lem_304, schemes_curves_eq_of_scheme_lem_304] at hcb
  refine ⟨(schemeIdealSchemeDef_18 I i j).base ((schemeIdealSchemeDef_14 I j i).base v), ?_⟩
  rw [hcb, core_arithmetic_eq_lem_15176]
  exact hy

private theorem schemes_curves_eq_of_ideal_scheme_lem_578 {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : SchemesCurvesNs714 (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {matrixDef_332 : P ⟶ schemeIdealSchemeDef_2 I x} {ay : P ⟶ schemeIdealSchemeDef_2 I y}
    (hax : matrixDef_332 ≫ idealDef_196 I x = q) (hay : ay ≫ idealDef_196 I y = q) :
    matrixDef_332 ≫ idealSchemeDef_36 I x = ay ≫ idealSchemeDef_36 I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : idealSchemeDef_28 (schemes_curves_prop_of_ideal_scheme_lem_322 I x y) q hq hxy ≫ schemeIdealSchemeDef I x y = q :=
    schemes_curves_eq_of_ideal_scheme_lem_662 _ _ _ _
  have e1 : matrixDef_332 = idealSchemeDef_28 (schemes_curves_prop_of_ideal_scheme_lem_322 I x y) q hq hxy ≫ schemeIdealSchemeDef_18 I x y := by
    refine schemes_curves_eq_of_ideal_scheme_lem_512 (schemes_curves_prop_of_ideal_scheme_lem_444 I x) q hq hx hax ?_
    rw [Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_668, hb1]
  have e2 : ay = (idealSchemeDef_28 (schemes_curves_prop_of_ideal_scheme_lem_322 I x y) q hq hxy ≫ schemeIdealSchemeDef_14 I x y)
      ≫ schemeIdealSchemeDef_18 I y x := by
    refine schemes_curves_eq_of_ideal_scheme_lem_512 (schemes_curves_prop_of_ideal_scheme_lem_444 I y) q hq hy hay ?_
    rw [Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_668, Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_244, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_198 I x y]

private noncomputable def schemeDef_246 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def schemeSchemeDef_50 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (schemeDef_246 g i).toScheme ⟶ X :=
  (schemeDef_246 g i).ι ≫ g

private theorem schemes_curves_eq_of_scheme_lem_38 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    schemeSchemeDef_50 g i = (schemeDef_246 g i).ι ≫ g := rfl

private theorem schemes_curves_prop_of_ideal_scheme_lem_280 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) (i : X.affineOpens) :
    SchemesCurvesNs714 (I.comap (schemeSchemeDef_50 g i)) :=
  schemes_curves_prop_of_ideal_scheme_lem_100 I _ g hg

private theorem schemes_curves_subset_of_scheme_lem_16 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(schemeSchemeDef_50 g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [schemes_curves_eq_of_scheme_lem_38, schemes_curves_eq_of_scheme_lem_304]
  exact schemes_curves_mem_of_scheme_lem_42 (schemeDef_246 g i) p

private noncomputable def matrixLinearDef_612 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) (i : X.affineOpens) :
    (schemeDef_246 g i).toScheme ⟶ schemeIdealSchemeDef_2 I i :=
  idealSchemeDef_28 (schemes_curves_prop_of_ideal_scheme_lem_444 I i) (schemeSchemeDef_50 g i) (schemes_curves_prop_of_ideal_scheme_lem_280 I g hg i)
    (schemes_curves_subset_of_scheme_lem_16 g i)

private theorem schemes_curves_eq_of_ideal_scheme_lem_694 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) (i : X.affineOpens) :
    matrixLinearDef_612 I g hg i ≫ idealDef_196 I i = schemeSchemeDef_50 g i :=
  schemes_curves_eq_of_ideal_scheme_lem_662 _ _ _ _

private noncomputable def schemeSchemeDef_6 {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (schemeDef_246 g i).toScheme)
    (fun i => (schemeDef_246 g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.schemes_curves_mem_of_scheme_lem_12 (g.base w)
      have hw : w ∈ Set.range ⇑(schemeDef_246 g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hw
      exact ⟨i, v, core_arithmetic_eq_lem_15176⟩)

private theorem schemes_curves_eq_of_scheme_lem_428 {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (schemeDef_246 g i).ι ≫ a = (schemeDef_246 g i).ι ≫ b) : a = b := by
  refine (schemeSchemeDef_6 g).hom_ext a b (fun i => ?_)
  exact h i

private theorem schemes_curves_eq_of_ideal_scheme_lem_488 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ (matrixLinearDef_612 I g hg x ≫ idealSchemeDef_36 I x)
      = pullback.snd (schemeDef_246 g x).ι (schemeDef_246 g y).ι
        ≫ (matrixLinearDef_612 I g hg y ≫ idealSchemeDef_36 I y) := by
  have hxy : pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g x
      = pullback.snd (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g y := by
    rw [schemes_curves_eq_of_scheme_lem_38, schemes_curves_eq_of_scheme_lem_38, ← Category.assoc, ← Category.assoc, pullback.condition]
  have h_step_hyp_53988 : SchemesCurvesNs714 (I.comap
      (pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g x)) := by
    have h : pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g x
        = (pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ (schemeDef_246 g x).ι) ≫ g := by
      rw [schemes_curves_eq_of_scheme_lem_38, Category.assoc]
    rw [h]
    exact schemes_curves_prop_of_ideal_scheme_lem_100 I _ g hg
  have hrx : Set.range ⇑(pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [schemes_curves_eq_of_scheme_lem_304]
    exact schemes_curves_subset_of_scheme_lem_16 g x (Set.mem_range_self _)
  have h_step_hyp_59334 : Set.range ⇑(pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [schemes_curves_eq_of_scheme_lem_304]
    exact schemes_curves_subset_of_scheme_lem_16 g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine schemes_curves_eq_of_ideal_scheme_lem_578 I x y
    (pullback.fst (schemeDef_246 g x).ι (schemeDef_246 g y).ι ≫ schemeSchemeDef_50 g x) h_step_hyp_53988 hrx h_step_hyp_59334 ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_694]
  · rw [Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_694, hxy]

private noncomputable def idealSchemeDef_108 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) : W ⟶ idealSchemeIdealDef_2 I :=
  (schemeSchemeDef_6 g).glueMorphisms (fun i => matrixLinearDef_612 I g hg i ≫ idealSchemeDef_36 I i)
    (fun x y => schemes_curves_eq_of_ideal_scheme_lem_488 I g hg x y)

private theorem schemes_curves_eq_of_ideal_scheme_lem_98 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) (i : X.affineOpens) :
    (schemeDef_246 g i).ι ≫ idealSchemeDef_108 I g hg = matrixLinearDef_612 I g hg i ≫ idealSchemeDef_36 I i :=
  (schemeSchemeDef_6 g).ι_glueMorphisms _ _ i

private theorem schemes_curves_eq_of_ideal_scheme_lem_744 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) : idealSchemeDef_108 I g hg ≫ idealSchemeDef_46 I = g := by
  refine schemes_curves_eq_of_scheme_lem_428 g (idealSchemeDef_108 I g hg ≫ idealSchemeDef_46 I) g (fun i => ?_)
  rw [← Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_98, Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_548, schemes_curves_eq_of_ideal_scheme_lem_694,
    schemes_curves_eq_of_scheme_lem_38]

private theorem schemes_curves_eq_of_ideal_scheme_lem_316 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : SchemesCurvesNs714 (I.comap g)) (b : W ⟶ idealSchemeIdealDef_2 I)
    (hb : b ≫ idealSchemeDef_46 I = g) : b = idealSchemeDef_108 I g hg := by
  refine schemes_curves_eq_of_scheme_lem_428 g b (idealSchemeDef_108 I g hg) (fun i => ?_)
  rw [schemes_curves_eq_of_ideal_scheme_lem_98]
  have hr : Set.range ⇑((schemeDef_246 g i).ι ≫ b).base ⊆ Set.range ⇑(idealSchemeDef_36 I i).base := by
    rintro _ ⟨p, rfl⟩
    refine schemes_curves_mem_of_ideal_scheme_lem_6 I i _ ?_
    rw [← schemes_curves_eq_of_scheme_lem_304, Category.assoc, hb]
    exact schemes_curves_subset_of_scheme_lem_16 g i (Set.mem_range_self p)
  have := schemes_curves_prop_of_ideal_scheme_lem_496 I i
  have hc : IsOpenImmersion.lift (idealSchemeDef_36 I i) ((schemeDef_246 g i).ι ≫ b) hr ≫ idealSchemeDef_36 I i
      = (schemeDef_246 g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have norm_le_lem_26 : IsOpenImmersion.lift (idealSchemeDef_36 I i) ((schemeDef_246 g i).ι ≫ b) hr ≫ idealDef_196 I i
      = schemeSchemeDef_50 g i := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_548 I i, ← Category.assoc, hc, Category.assoc, hb, schemes_curves_eq_of_scheme_lem_38]
  have hc3 : IsOpenImmersion.lift (idealSchemeDef_36 I i) ((schemeDef_246 g i).ι ≫ b) hr
      = matrixLinearDef_612 I g hg i :=
    schemes_curves_eq_of_ideal_scheme_lem_512 (schemes_curves_prop_of_ideal_scheme_lem_444 I i) (schemeSchemeDef_50 g i) (schemes_curves_prop_of_ideal_scheme_lem_280 I g hg i)
      (schemes_curves_subset_of_scheme_lem_16 g i) norm_le_lem_26 (schemes_curves_eq_of_ideal_scheme_lem_694 I g hg i)
  rw [← hc, hc3]

private theorem schemes_curves_prop_of_ideal_scheme_lem_102 {X : Scheme.{u}} (I : X.IdealSheafData) :
    SchemesCurvesNs742 (idealSchemeDef_46 I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (idealSchemeDef_36 I i) := fun i =>
      schemes_curves_prop_of_ideal_scheme_lem_496 I i
    refine SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_514 (I.comap (idealSchemeDef_46 I))
      (fun i => schemeIdealSchemeDef_2 I i) (fun i => idealSchemeDef_36 I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := schemes_curves_exists_of_ideal_scheme_lem_6 I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_ideal_scheme_lem_548]
      exact (schemes_curves_prop_of_ideal_scheme_lem_444 I i).2.1
  · intro W g hg
    exact ⟨idealSchemeDef_108 I g hg, schemes_curves_eq_of_ideal_scheme_lem_744 I g hg,
      fun b hb => schemes_curves_eq_of_ideal_scheme_lem_316 I g hg b hb⟩

theorem scheme_exists_of_ideal_lem_20 (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), SchemesCurvesNs742 π I :=
  ⟨idealSchemeIdealDef_2 I, idealSchemeDef_46 I, schemes_curves_prop_of_ideal_scheme_lem_102 I⟩

noncomputable section

noncomputable def SchemesCurvesNs690 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (scheme_exists_of_ideal_lem_20 X I).choose

noncomputable def SchemesCurvesNs690.proj {X : Scheme.{u}} (I : X.IdealSheafData) : SchemesCurvesNs690 I ⟶ X :=
  (scheme_exists_of_ideal_lem_20 X I).choose_spec.choose

end

theorem SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 {X : Scheme.{u}} (I : X.IdealSheafData) :
    SchemesCurvesNs742 (SchemesCurvesNs690.proj I) I :=
  (scheme_exists_of_ideal_lem_20 X I).choose_spec.choose_spec

end SchemesCurvesNs936
