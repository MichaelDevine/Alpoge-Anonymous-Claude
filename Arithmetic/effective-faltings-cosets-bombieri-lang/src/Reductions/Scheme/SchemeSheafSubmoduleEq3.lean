import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Scheme.SchemePolyIdeal2
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafPoly2
import Reductions.Scheme.SchemeSheafIdeal8

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

universe u

private theorem sum_eq_of_ideal_ring_hom_lem {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (aux_sym_5060 : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have h_step_48857 : s ∈ Ideal.map φ I := by
    rw [aux_sym_5060]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at h_step_48857
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp h_step_48857
  choose a ha hφa using fun i => (gg i).2
  have h_step_24490 : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← aux_sym_5060]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d h_step_12493 using h_step_24490
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => h_step_12493 i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, h_step_12493 i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem mem_of_scheme_lem_9 {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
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
    have aux_sym_3753 : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← aux_sym_3753, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem eq_of_scheme_lem_191 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem eq_of_scheme_lem_182 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem of_scheme_lem_438 {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem eq_of_scheme_lem_326 {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← eq_of_scheme_lem_191 (U.ι ≫ g) (by simp)]
  exact eq_of_scheme_lem_182 U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem eq_of_scheme_lem_504 {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, schemeRingHomDef_19 (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (schemeRingHomDef_10 g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := of_scheme_lem_438 U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := eq_of_scheme_lem_326 U g hle hle'
  simp only [scheme_eq_lem_21, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    scheme_lem_29]

theorem eq_of_scheme_ideal_lem_9 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ schemeIdealDef_5 I),
      h ≫ SchemePolyNs.schemeIdealRingHomDef I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, h_step_26873⟩ := h_step_47782 w
  have aux_sym_5060 : Ideal.map (schemeRingHomDef_10 g (V : W.Opens)) I = Ideal.span {s} :=
    (ideal_comap_eq_of_scheme_lem I g V).symm.trans h_step_26873
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    sum_eq_of_ideal_ring_hom_lem I (schemeRingHomDef_10 g (V : W.Opens)) s aux_sym_5060 hs
  obtain ⟨i, hi⟩ := mem_of_scheme_lem_9 c d hsum w hwV
  have h_step_46249 : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, schemeRingHomDef_10 g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (schemeRingHomDef_10 g (V : W.Opens) r) :=
    fun r => of_scheme_lem_516 g hUV r
  have hcomp : schemeRingHomDef_10 g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (schemeRingHomDef_10 g (V : W.Opens)) :=
    RingHom.ext hres
  have h_step_18986 : Ideal.map (schemeRingHomDef_10 g (W.basicOpen (d i))) I
      = Ideal.span {schemeRingHomDef_10 g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (schemeRingHomDef_10 g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, aux_sym_5060, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have h_step_46130 : schemeRingHomDef_10 g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := eq_of_scheme_lem_504 (W.basicOpen (d i)) g
  have h_step_41060 : Ideal.map (schemeRingHomDef_19 ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {schemeRingHomDef_19 ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (schemeRingHomDef_19 ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (schemeRingHomDef_10 g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, h_step_18986, Ideal.map_span, Set.image_singleton, he]
  have h_step_19830 : schemeRingHomDef_19 ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact aux_mem_lem_282 e h_step_46130
  obtain ⟨h, hh, -⟩ :=
    eq_of_scheme_ideal_lem_4 I ((W.basicOpen (d i)).ι ≫ g) (a i) h_step_41060 h_step_19830
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def schemeDef_16 {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem eq_of_scheme_ideal_lem_6 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap g)) :
    ∃ h : W ⟶ schemeIdealDef_5 I, h ≫ SchemePolyNs.schemeIdealRingHomDef I = g := by
  choose U hU h hh using fun w => eq_of_scheme_ideal_lem_9 I g h_step_47782 w
  have h_step_6623 : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine eq_of_scheme_ideal_lem _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ SchemePolyNs.schemeIdealRingHomDef I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (schemeSheafIdealDef_3 I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((schemeSheafIdealDef_3 I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact AuxNs5008.comap_of_scheme_sheaf_lem_82 h_step_47782 _
  refine ⟨(schemeDef_16 U hU).glueMorphisms h (fun x y => h_step_6623 x y), ?_⟩
  refine (schemeDef_16 U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (schemeDef_16 U hU).ι_glueMorphisms h (fun x y => h_step_6623 x y) x]
  exact hh x

theorem of_ideal_lem_72 {R : Type u} [CommRing R] (I : Ideal R) :
    AuxNs5124 (SchemePolyNs.schemeIdealRingHomDef I) (schemeSheafIdealDef_3 I) := by
  refine And.intro (aux_sym_1551 I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := eq_of_scheme_ideal_lem_6 I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine eq_of_scheme_ideal_lem h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end AuxNs6572
