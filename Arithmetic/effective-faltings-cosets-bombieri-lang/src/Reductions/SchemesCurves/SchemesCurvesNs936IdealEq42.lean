import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemesCurvesNs936

private theorem ideal_eq_lem_42 {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsIso φ]
    (J : Ideal R) (s : S) (h : J.map φ.hom = Ideal.span {s}) :
    J = Ideal.span {(CategoryTheory.inv φ).hom s} := by
  have hcomp : (CategoryTheory.inv φ).hom.comp φ.hom = RingHom.id R := by
    ext x
    simp
  calc J = (J.map φ.hom).map (CategoryTheory.inv φ).hom := by
        rw [Ideal.map_map, hcomp, Ideal.map_id]
    _ = (Ideal.span {s}).map (CategoryTheory.inv φ).hom := by rw [h]
    _ = Ideal.span {(CategoryTheory.inv φ).hom s} := by rw [Ideal.map_span, Set.image_singleton]

private theorem schemes_curves_prop_of_scheme_lem_626 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {W : X.Opens} {V : Y.Opens} (hV : f ''ᵁ W = V) (e : W ≤ f ⁻¹ᵁ V) :
    IsIso (f.appLE V W e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

private theorem schemes_curves_le_of_scheme_lem_122 {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ W := by
  obtain ⟨tensorLiouvilleDef_40, hVs, hxV, hVW⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open
      (show x ∈ (W : Set X) from hx) W.isOpen
  obtain ⟨V, h_step_hyp_35314, rfl⟩ := hVs
  exact ⟨⟨V, h_step_hyp_35314⟩, hxV, fun y hy => hVW hy⟩

theorem SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_424 {X U : Scheme.{u}}
    {I : X.IdealSheafData} (hI : SchemesCurvesNs714 I) (f : U ⟶ X) [IsOpenImmersion f] :
    SchemesCurvesNs714 (I.comap f) := by
  intro x
  obtain ⟨V, g, hxV, hg, h_step_hyp_8528⟩ := hI (f.base x)
  have polynomial_rings_le_lem_1622 : IsAffineOpen (V : X.Opens) := V.2
  obtain ⟨W, hxW, h_le_hyp_9018⟩ := schemes_curves_le_of_scheme_lem_122 x (f ⁻¹ᵁ (V : X.Opens)) hxV
  have h_analytic_hyp_30 : IsAffineOpen (W : U.Opens) := W.2
  have h_mem_hyp_1284 : f.base x ∈ (f ''ᵁ (W : U.Opens)) := ⟨x, hxW, rfl⟩
  obtain ⟨r, hr1, norm_le_lem_480⟩ := polynomial_rings_le_lem_1622.exists_basicOpen_le (⟨f.base x, h_mem_hyp_1284⟩ : (f ''ᵁ (W : U.Opens))) hxV
  have h_step_hyp_34678 : f ⁻¹ᵁ (X.basicOpen r) ≤ (W : U.Opens) := by
    rw [← Scheme.Hom.preimage_image_eq f (W : U.Opens)]
    exact fun y hy => hr1 hy
  have artin_galois_eq_lem_1764 : U.basicOpen ((f.appLE (V : X.Opens) (W : U.Opens) h_le_hyp_9018).hom r)
      = f ⁻¹ᵁ (X.basicOpen r) := by
    rw [show (f.appLE (V : X.Opens) (W : U.Opens) h_le_hyp_9018).hom r
          = (U.presheaf.map (homOfLE h_le_hyp_9018).op).hom ((f.app (V : X.Opens)).hom r) from rfl,
      Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_eq_right.mpr h_step_hyp_34678
  have h_step_hyp_41334 : IsAffineOpen (f ⁻¹ᵁ (X.basicOpen r)) := by
    rw [← artin_galois_eq_lem_1764]
    exact h_analytic_hyp_30.basicOpen _
  have h_le_hyp_12730 : X.basicOpen r ≤ f.opensRange := by
    intro y hy
    obtain ⟨z, _, hz⟩ := hr1 hy
    exact ⟨z, hz⟩
  have h_step_hyp_6472 : f ''ᵁ (f ⁻¹ᵁ (X.basicOpen r)) = X.basicOpen r :=
    (f.image_preimage_eq_opensRange_inf (X.basicOpen r)).trans (inf_eq_right.mpr h_le_hyp_12730)
  have : IsIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl) :=
    schemes_curves_prop_of_scheme_lem_626 f h_step_hyp_6472 le_rfl
  have e1 : (I.ideal V).map (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
      = I.ideal ⟨X.basicOpen r, polynomial_rings_le_lem_1622.basicOpen r⟩ := I.map_ideal_basicOpen V r
  rw [h_step_hyp_8528, Ideal.map_span, Set.image_singleton] at e1
  refine ⟨⟨f ⁻¹ᵁ (X.basicOpen r), h_step_hyp_41334⟩,
    (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom g), norm_le_lem_480, ?_, ?_⟩
  · refine schemes_curves_mem_lem_52
      (asIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl)) ?_
    have := polynomial_rings_le_lem_1622.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(X, X.basicOpen r) hg
  · have mvpoly_poly_coeff_eq_lem_106 := I.schemes_curves_eq_of_ideal_lem_278 f ⟨X.basicOpen r, polynomial_rings_le_lem_1622.basicOpen r⟩
      ⟨f ⁻¹ᵁ (X.basicOpen r), h_step_hyp_41334⟩ le_rfl
    rw [← e1, Ideal.map_span, Set.image_singleton] at mvpoly_poly_coeff_eq_lem_106
    exact mvpoly_poly_coeff_eq_lem_106

theorem SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_514 {X : Scheme.{u}} (I : X.IdealSheafData)
    {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, SchemesCurvesNs714 (I.comap (f i))) :
    SchemesCurvesNs714 I := by
  intro x
  obtain ⟨i, u, hu⟩ := hcover x
  obtain ⟨W, s, hxW, hs, hWs⟩ := h i u
  have h_analytic_hyp_30 : IsAffineOpen (W : (U i).Opens) := W.2
  have h_step_hyp_28078 : IsAffineOpen (f i ''ᵁ (W : (U i).Opens)) := h_analytic_hyp_30.image_of_isOpenImmersion (f i)
  have hpre : (f i) ⁻¹ᵁ (f i ''ᵁ (W : (U i).Opens)) = (W : (U i).Opens) :=
    Scheme.Hom.preimage_image_eq (f i) _
  have e : (W : (U i).Opens) ≤ (f i) ⁻¹ᵁ (f i ''ᵁ (W : (U i).Opens)) := hpre.ge
  have : IsIso ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e) :=
    schemes_curves_prop_of_scheme_lem_626 (f i) rfl e
  have key := I.schemes_curves_eq_of_ideal_lem_278 (f i) ⟨f i ''ᵁ (W : (U i).Opens), h_step_hyp_28078⟩ W e
  rw [hWs] at key
  refine ⟨⟨f i ''ᵁ (W : (U i).Opens), h_step_hyp_28078⟩,
    (CategoryTheory.inv ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e)).hom s,
    ?_, ?_, ?_⟩
  · exact ⟨u, hxW, hu⟩
  · exact schemes_curves_mem_lem_52
      (asIso (CategoryTheory.inv
        ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e))) hs
  · exact ideal_eq_lem_42 _ _ _ key.symm

theorem SchemesCurvesNs742.core_arithmetic_prop_of_inj_lem {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) (U : X.Opens) :
    SchemesCurvesNs742 (π ∣_ U) (I.comap U.ι) := by
  have key : ∀ {W : Scheme.{u}} (g : W ⟶ U.toScheme),
      (I.comap U.ι).comap g = I.comap (g ≫ U.ι) := by
    intro W g
    rw [Scheme.IdealSheafData.comap_comp]
  constructor
  · rw [key (π ∣_ U), morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
    exact h.1.schemes_curves_prop_of_ideal_scheme_lem_424 (π ⁻¹ᵁ U).ι
  · intro W g hg
    rw [key g] at hg
    obtain ⟨k, hk, hk'⟩ := h.2 W (g ≫ U.ι) hg
    have hrange : Set.range ⇑k.base ⊆ Set.range ⇑(π ⁻¹ᵁ U).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      show π.base (k.base w) ∈ U
      have h1 : (k ≫ π).base w = (g ≫ U.ι).base w := by rw [hk]
      have h2 : π.base (k.base w) = U.ι.base (g.base w) := h1
      rw [h2]
      exact (g.base w).2
    refine ⟨IsOpenImmersion.lift (π ⁻¹ᵁ U).ι k hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (π ⁻¹ᵁ U).ι k hrange ≫ π ∣_ U = g
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      exact hk
    · intro y hy
      have hy' : y ≫ π ∣_ U = g := hy
      rw [← cancel_mono (π ⁻¹ᵁ U).ι, IsOpenImmersion.lift_fac]
      refine hk' _ ?_
      show (y ≫ (π ⁻¹ᵁ U).ι) ≫ π = g ≫ U.ι
      rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']

private theorem schemes_curves_eq_of_scheme_lem_218 {W U X : Scheme.{u}} (g : W ⟶ X) (f : U ⟶ X)
    [IsOpenImmersion f] (w : W) (hw : g.base w ∈ Set.range ⇑f.base) :
    ∃ z : ↥(pullback g f), (pullback.fst g f).base z = w := by
  have hrange : Set.range ⇑((g ⁻¹ᵁ f.opensRange).ι ≫ g).base ⊆ Set.range ⇑f.base := by
    rintro _ ⟨v, rfl⟩
    exact v.2
  have hl : IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange ≫ f
      = (g ⁻¹ᵁ f.opensRange).ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hm := pullback.lift_fst (g ⁻¹ᵁ f.opensRange).ι
    (IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange) hl.symm
  refine ⟨(pullback.lift (g ⁻¹ᵁ f.opensRange).ι
    (IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange) hl.symm).base
      ⟨w, show w ∈ g ⁻¹ᵁ f.opensRange from hw⟩, ?_⟩
  have h3 := congrArg (fun t : (g ⁻¹ᵁ f.opensRange).toScheme ⟶ W => t.base
    ⟨w, show w ∈ g ⁻¹ᵁ f.opensRange from hw⟩) hm
  exact h3

private noncomputable def schemeDef_98 {X W : Scheme.{u}} {ι : Type v} (U : ι → Scheme.{u})
    (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i => pullback g (f i)) (fun i => pullback.fst g (f i))
    (fun w => by
      obtain ⟨i, hi⟩ := hcover (g.base w)
      obtain ⟨z, hz⟩ := schemes_curves_eq_of_scheme_lem_218 g (f i) w hi
      exact ⟨i, z, hz⟩)
    (fun i => inferInstance)

private theorem schemes_curves_eq_of_scheme_lem_1102 {X W T : Scheme.{u}} {ι : Type v}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X) {a b : W ⟶ T}
    (h : ∀ i, pullback.fst g (f i) ≫ a = pullback.fst g (f i) ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext (schemeDef_98 U f hcover g) a b (fun i => ?_)
  exact h i

private theorem schemes_curves_eq_of_scheme_lem_628 {X W T : Scheme.{u}} {ι : Type v}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X)
    (k : ∀ i, pullback g (f i) ⟶ T)
    (hk : ∀ i j, pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫ k i
        = pullback.snd (pullback.fst g (f i)) (pullback.fst g (f j)) ≫ k j) :
    ∃ φ : W ⟶ T, ∀ i, pullback.fst g (f i) ≫ φ = k i := by
  have hk' : ∀ i j,
      pullback.fst ((schemeDef_98 U f hcover g).f i) ((schemeDef_98 U f hcover g).f j) ≫ k i
        = pullback.snd ((schemeDef_98 U f hcover g).f i)
            ((schemeDef_98 U f hcover g).f j) ≫ k j :=
    fun i j => hk i j
  refine ⟨Scheme.Cover.glueMorphisms (schemeDef_98 U f hcover g) k hk', fun i => ?_⟩
  exact Scheme.Cover.ι_glueMorphisms (schemeDef_98 U f hcover g) k hk' i

private theorem schemes_curves_eq_of_ideal_scheme_lem_660 {X X' T : Scheme.{u}} (π : X' ⟶ X)
    (I : X.IdealSheafData)
    {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, SchemesCurvesNs742 (pullback.snd π (f i)) (I.comap (f i)))
    {a b : T ⟶ X'} (hab : a ≫ π = b ≫ π) (hc : SchemesCurvesNs714 (I.comap (a ≫ π))) :
    a = b := by
  refine schemes_curves_eq_of_scheme_lem_1102 U f hcover (a ≫ π) fun i => ?_
  have h_diff_on_diff_eventually_hyp : pullback.fst (a ≫ π) (f i) ≫ (a ≫ π) = pullback.snd (a ≫ π) (f i) ≫ f i :=
    pullback.condition
  have ha' : (pullback.fst (a ≫ π) (f i) ≫ a) ≫ π = pullback.snd (a ≫ π) (f i) ≫ f i := by
    rw [Category.assoc]; exact h_diff_on_diff_eventually_hyp
  have hb' : (pullback.fst (a ≫ π) (f i) ≫ b) ≫ π = pullback.snd (a ≫ π) (f i) ≫ f i := by
    rw [Category.assoc, ← hab]; exact h_diff_on_diff_eventually_hyp
  have h_step_hyp_22614 : SchemesCurvesNs714 ((I.comap (f i)).comap (pullback.snd (a ≫ π) (f i))) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← h_diff_on_diff_eventually_hyp, Scheme.IdealSheafData.comap_comp]
    exact hc.schemes_curves_prop_of_ideal_scheme_lem_424 _
  have hAB := (h i).inj_eq_of_mvpoly_poly_lem h_step_hyp_22614
    (pullback.lift_snd (pullback.fst (a ≫ π) (f i) ≫ a) (pullback.snd (a ≫ π) (f i)) ha')
    (pullback.lift_snd (pullback.fst (a ≫ π) (f i) ≫ b) (pullback.snd (a ≫ π) (f i)) hb')
  have h1 := pullback.lift_fst (pullback.fst (a ≫ π) (f i) ≫ a) (pullback.snd (a ≫ π) (f i)) ha'
  have h2 := pullback.lift_fst (pullback.fst (a ≫ π) (f i) ≫ b) (pullback.snd (a ≫ π) (f i)) hb'
  rw [← h1, ← h2, hAB]

theorem SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_514 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (I : X.IdealSheafData) {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, SchemesCurvesNs742 (pullback.snd π (f i)) (I.comap (f i))) :
    SchemesCurvesNs742 π I := by
  constructor
  · refine SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_514 (I.comap π) (fun i => pullback π (f i))
      (fun i => pullback.fst π (f i)) (fun x' => ?_) ?_
    · obtain ⟨i, hi⟩ := hcover (π.base x')
      obtain ⟨z, hz⟩ := schemes_curves_eq_of_scheme_lem_218 π (f i) x' hi
      exact ⟨i, z, hz⟩
    · intro i
      have hq : (I.comap π).comap (pullback.fst π (f i))
          = (I.comap (f i)).comap (pullback.snd π (f i)) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullback.condition]
      rw [hq]
      exact (h i).1
  · intro W g hg
    have h_step_hyp_22614 : ∀ i, SchemesCurvesNs714 ((I.comap (f i)).comap (pullback.snd g (f i))) := by
      intro i
      have hq : (I.comap (f i)).comap (pullback.snd g (f i))
          = (I.comap g).comap (pullback.fst g (f i)) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullback.condition]
      rw [hq]
      exact hg.schemes_curves_prop_of_ideal_scheme_lem_424 _
    choose k schemes_curves_mem_lem_272 _ using fun i => (h i).2 (pullback g (f i)) (pullback.snd g (f i)) (h_step_hyp_22614 i)
    have h_step_hyp_50266 : ∀ i, k i ≫ pullback.fst π (f i) ≫ π = pullback.fst g (f i) ≫ g := by
      intro i
      rw [pullback.condition, ← Category.assoc, schemes_curves_mem_lem_272 i, ← pullback.condition]
    have h_step_hyp_4224 : ∀ i j, pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
          (k i ≫ pullback.fst π (f i))
        = pullback.snd (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
          (k j ≫ pullback.fst π (f j)) := by
      intro i j
      refine schemes_curves_eq_of_ideal_scheme_lem_660 π I U f hcover h ?_ ?_
      · simp only [Category.assoc]
        rw [h_step_hyp_50266 i, h_step_hyp_50266 j, ← Category.assoc, ← Category.assoc, pullback.condition]
      · have heq : (pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
              (k i ≫ pullback.fst π (f i))) ≫ π
            = (pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
              pullback.fst g (f i)) ≫ g := by
          rw [Category.assoc, Category.assoc, h_step_hyp_50266 i, ← Category.assoc]
        rw [heq, Scheme.IdealSheafData.comap_comp]
        exact hg.schemes_curves_prop_of_ideal_scheme_lem_424 _
    obtain ⟨φ, hφ⟩ :=
      schemes_curves_eq_of_scheme_lem_628 U f hcover g
        (fun i => k i ≫ pullback.fst π (f i)) h_step_hyp_4224
    have h_step_hyp_41532 : φ ≫ π = g := by
      refine schemes_curves_eq_of_scheme_lem_1102 U f hcover g fun i => ?_
      rw [← Category.assoc, hφ i, Category.assoc, h_step_hyp_50266 i]
    refine ⟨φ, h_step_hyp_41532, fun y hy => ?_⟩
    have hy' : y ≫ π = g := hy
    refine schemes_curves_eq_of_ideal_scheme_lem_660 π I U f hcover h (by rw [hy', h_step_hyp_41532]) ?_
    rw [hy']
    exact hg

end SchemesCurvesNs936
