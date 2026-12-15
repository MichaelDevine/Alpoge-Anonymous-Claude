import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936RingPoly128
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme64
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

universe u

private theorem sum_exists_of_ideal_lem {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (mvpoly_poly_coeff_eq_lem_106 : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have h_mem_hyp_3808 : s ∈ Ideal.map φ I := by
    rw [mvpoly_poly_coeff_eq_lem_106]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at h_mem_hyp_3808
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp h_mem_hyp_3808
  choose a ha hφa using fun i => (gg i).2
  have h_exists_hyp_212 : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← mvpoly_poly_coeff_eq_lem_106]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d h_diff_on_diff_hyp_6 using h_exists_hyp_212
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => h_diff_on_diff_hyp_6 i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, h_diff_on_diff_hyp_6 i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem schemes_curves_exists_of_sum_scheme_lem {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
    (c d : Fin n → ↥Γ(X, V)) (hsum : ∑ i, c i * d i = 1) (w : ↥X) (hw : w ∈ V) :
    ∃ i, w ∈ X.basicOpen (d i) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, (X.presheaf.germ V w hw).hom (d i)
      ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon i ((X.mem_basicOpen (d i) w hw).mpr hu)
  have h1 : (1 : ↥(X.presheaf.stalk w)) ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    have matrix_linear_le_lem_796 : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← matrix_linear_le_lem_796, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem schemes_curves_eq_of_scheme_lem_406 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem schemes_curves_eq_of_scheme_lem_388 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem schemes_curves_prop_of_scheme_lem_736 {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem schemes_curves_eq_of_scheme_lem_710 {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← schemes_curves_eq_of_scheme_lem_406 (U.ι ≫ g) (by simp)]
  exact schemes_curves_eq_of_scheme_lem_388 U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem schemes_curves_eq_of_scheme_lem_1122 {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, schemeSchemeDef_34 (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (schemeDef_64 g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := schemes_curves_prop_of_scheme_lem_736 U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := schemes_curves_eq_of_scheme_lem_710 U g hle hle'
  simp only [scheme_eq_lem_98, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    scheme_eq_lem_78]

theorem scheme_exists_of_ideal_lem_12 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ idealSchemeIdealDef_6 I),
      h ≫ SchemesCurvesNs310.idealDef_60 I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, h_mem_hyp_2074⟩ := h_step_hyp_53988 w
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map (schemeDef_64 g (V : W.Opens)) I = Ideal.span {s} :=
    (ideal_eq_of_scheme_lem_30 I g V).symm.trans h_mem_hyp_2074
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    sum_exists_of_ideal_lem I (schemeDef_64 g (V : W.Opens)) s mvpoly_poly_coeff_eq_lem_106 hs
  obtain ⟨i, hi⟩ := schemes_curves_exists_of_sum_scheme_lem c d hsum w hwV
  have h_step_hyp_52250 : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, schemeDef_64 g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (schemeDef_64 g (V : W.Opens) r) :=
    fun r => schemes_curves_eq_of_scheme_lem_1188 g hUV r
  have hcomp : schemeDef_64 g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (schemeDef_64 g (V : W.Opens)) :=
    RingHom.ext hres
  have h_ideal_hyp_62 : Ideal.map (schemeDef_64 g (W.basicOpen (d i))) I
      = Ideal.span {schemeDef_64 g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (schemeDef_64 g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, mvpoly_poly_coeff_eq_lem_106, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have h_step_hyp_52096 : schemeDef_64 g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := schemes_curves_eq_of_scheme_lem_1122 (W.basicOpen (d i)) g
  have h_step_hyp_46490 : Ideal.map (schemeSchemeDef_34 ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {schemeSchemeDef_34 ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (schemeSchemeDef_34 ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (schemeDef_64 g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, h_ideal_hyp_62, Ideal.map_span, Set.image_singleton, he]
  have h_step_hyp_22428 : schemeSchemeDef_34 ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact schemes_curves_mem_lem_52 e h_step_hyp_52096
  obtain ⟨h, hh, -⟩ :=
    schemes_curves_subset_of_ideal_scheme_lem_10 I ((W.basicOpen (d i)).ι ≫ g) (a i) h_step_hyp_46490 h_step_hyp_22428
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def schemeDef_18 {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem schemes_curves_eq_of_ideal_scheme_lem_454 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap g)) :
    ∃ h : W ⟶ idealSchemeIdealDef_6 I, h ≫ SchemesCurvesNs310.idealDef_60 I = g := by
  choose U hU h hh using fun w => scheme_exists_of_ideal_lem_12 I g h_step_hyp_53988 w
  have h_eq_hyp_1154 : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine schemes_curves_eq_of_ideal_scheme_lem_28 _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ SchemesCurvesNs310.idealDef_60 I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (idealSchemeIdealDef_16 I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((idealSchemeIdealDef_16 I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_424 h_step_hyp_53988 _
  refine ⟨(schemeDef_18 U hU).glueMorphisms h (fun x y => h_eq_hyp_1154 x y), ?_⟩
  refine (schemeDef_18 U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (schemeDef_18 U hU).ι_glueMorphisms h (fun x y => h_eq_hyp_1154 x y) x]
  exact hh x

theorem schemes_curves_prop_of_ideal_lem_200 {R : Type u} [CommRing R] (I : Ideal R) :
    SchemesCurvesNs742 (SchemesCurvesNs310.idealDef_60 I) (idealSchemeIdealDef_16 I) := by
  refine And.intro (schemes_curves_prop_of_ideal_lem_30 I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := schemes_curves_eq_of_ideal_scheme_lem_454 I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine schemes_curves_eq_of_ideal_scheme_lem_28 h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end SchemesCurvesNs936
