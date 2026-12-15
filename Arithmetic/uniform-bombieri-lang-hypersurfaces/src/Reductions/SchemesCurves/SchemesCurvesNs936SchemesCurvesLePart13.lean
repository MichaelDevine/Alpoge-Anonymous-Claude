import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SumExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936GeometryIdealAbsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_le_of_ideal_scheme_lem_14 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_right

private theorem schemes_curves_eq_of_scheme_lem_270 {X : Scheme.{u}} (U : X.Opens) {W : Scheme.{u}}
    {a b : W ⟶ U.toScheme} (h : a ≫ U.ι = b ≫ U.ι) : a = b := by
  have : Mono U.ι := inferInstance
  exact (cancel_mono U.ι).mp h

private theorem schemes_curves_eq_of_scheme_lem_1140 {X Y : Scheme.{u}} {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : ↥X, ∃ i, x ∈ W i) (a b : X ⟶ Y)
    (h : ∀ i, (W i).ι ≫ a = (W i).ι ≫ b) : a = b := by
  refine (Scheme.Cover.mkOfCovers ι (fun i => (W i).toScheme) (fun i => (W i).ι) ?_ ?_).hom_ext
    a b ?_
  · intro x
    obtain ⟨i, hi⟩ := hW x
    have hx : x ∈ Set.range ⇑(W i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hi
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, hy⟩
  · intro i
    infer_instance
  · intro i
    exact h i

private theorem SchemeSchemeStruct4 {P : Scheme.{u}} {U : P.Opens}
    (hU : IsAffineOpen U) :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (U.toScheme ≅ Spec (CommRingCat.of R)) :=
  ⟨↥Γ(P, U), inferInstance, ⟨hU.isoSpec⟩⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_750 {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (I J : X.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have hV : IsAffineOpen (f ''ᵁ (V : U.Opens)) := V.2.image_of_isOpenImmersion f
  have he : (V : U.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : U.Opens)) := by
    simp [Scheme.Hom.preimage_image_eq]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (I * J) f ⟨_, hV⟩ V he]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Ideal.map_mul]

theorem ideal_eq_lem_344 (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ J : Ideal R, idealSchemeIdealDef_16 J = I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩), ?_⟩
  have h := (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of R))).symm_apply_apply I
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  rw [ideal_scheme_eq_lem_60, Ideal.map_map, ← CommRingCat.hom_comp,
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact h

theorem schemes_curves_eq_of_ideal_scheme_lem_732 {X Y P : Scheme.{u}} (f : X ⟶ Y) (u v : Y ⟶ P)
    (𝔟 : Y.IdealSheafData) (h_step_hyp_48690 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v) :
    (𝔟.comap f).subschemeι ≫ f ≫ u = (𝔟.comap f).subschemeι ≫ f ≫ v := by
  obtain ⟨t, ht⟩ : ∃ t : (𝔟.comap f).subscheme ⟶ 𝔟.subscheme,
      (𝔟.comap f).subschemeι ≫ f = t ≫ 𝔟.subschemeι :=
    ⟨(𝔟.comapIso f).hom ≫ Limits.pullback.snd f 𝔟.subschemeι, by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]⟩
  calc (𝔟.comap f).subschemeι ≫ f ≫ u
      = t ≫ 𝔟.subschemeι ≫ u := by rw [← Category.assoc, ht, Category.assoc]
    _ = t ≫ 𝔟.subschemeι ≫ v := by rw [h_step_hyp_48690]
    _ = (𝔟.comap f).subschemeι ≫ f ≫ v := by rw [← Category.assoc, ← ht, Category.assoc]

theorem schemes_curves_eq_of_ideal_scheme_lem_466 {V V₁ P : Scheme.{u}} (f : V₁ ⟶ V) (u v : V ⟶ P)
    (𝔟 : V.IdealSheafData) (h_step_hyp_48690 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v)
    (e h_ideal_hyp_32 : V₁.IdealSheafData) (hmul : e * h_ideal_hyp_32 = 𝔟.comap f) :
    h_ideal_hyp_32.subschemeι ≫ f ≫ u = h_ideal_hyp_32.subschemeι ≫ f ≫ v := by
  have hle : 𝔟.comap f ≤ h_ideal_hyp_32 := by
    rw [← hmul]
    exact schemes_curves_le_of_ideal_scheme_lem_14 e h_ideal_hyp_32
  obtain ⟨t, ht⟩ : ∃ t : h_ideal_hyp_32.subscheme ⟶ (𝔟.comap f).subscheme,
      t ≫ (𝔟.comap f).subschemeι = h_ideal_hyp_32.subschemeι :=
    ⟨Scheme.IdealSheafData.inclusion hle, Scheme.IdealSheafData.inclusion_subschemeι hle⟩
  have h3 := schemes_curves_eq_of_ideal_scheme_lem_732 f u v 𝔟 h_step_hyp_48690
  calc h_ideal_hyp_32.subschemeι ≫ f ≫ u
      = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ u := by rw [ht]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ u) := by rw [Category.assoc]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ v) := by rw [h3]
    _ = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ v := by rw [Category.assoc]
    _ = h_ideal_hyp_32.subschemeι ≫ f ≫ v := by rw [ht]

theorem schemes_curves_prop_of_ideal_scheme_lem_116 {R : Type u} [CommRing R] {B W : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of R)) (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hp : SchemesCurvesNs742 p J) (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_ideal_hyp_32 : W.IdealSheafData)
    (h_step_hyp_48690 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (analyticMatrixDef : J.comap ρ = J.comap ρ')
    (h_step_hyp_53988 : SchemesCurvesNs714 (J.comap ρ))
    (hfac : J.comap ρ * h_ideal_hyp_32 = 𝔞)
    (h h' : W ⟶ B) (hh : h ≫ p = ρ) (hh' : h' ≫ p = ρ') :
    h_ideal_hyp_32.subschemeι ≫ h = h_ideal_hyp_32.subschemeι ≫ h' := by
  obtain ⟨I, rfl⟩ := ideal_eq_lem_344 R J
  have hq : SchemesCurvesNs742 (SchemesCurvesNs310.idealDef_60 I) (idealSchemeIdealDef_16 I) := schemes_curves_prop_of_ideal_lem_200 I
  obtain ⟨β, hβ⟩ := hq.convex_measure_prop_lem_20 p hp.1
  obtain ⟨α, hα⟩ := hp.convex_measure_prop_lem_20 (SchemesCurvesNs310.idealDef_60 I) hq.1
  have hβα : β ≫ α = 𝟙 B := by
    refine hp.convex_measure_eq_lem_44 hp.1 ?_ ?_
    · rw [Category.assoc, hα, hβ]
    · rw [Category.id_comp]
  have key := schemes_curves_eq_of_ideal_scheme_lem_346 I ρ ρ' 𝔞 h_ideal_hyp_32 (h ≫ β) (h' ≫ β) h_step_hyp_48690 analyticMatrixDef h_step_hyp_53988 hfac
    (by rw [Category.assoc, hβ, hh]) (by rw [Category.assoc, hβ, hh'])
  have hfin := congrArg (fun m => m ≫ α) key
  simp only [Category.assoc, hβα, Category.comp_id] at hfin
  exact hfin

theorem schemes_curves_prop_of_ideal_scheme_lem_464 {P P₁ V V₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z : P.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (ψ ψ' : V ⟶ P)
    (IsConvexMeasureExistsPred82 : Z.comap ψ = Z.comap ψ') (ρ : V₁ ⟶ V)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((Z.comap ψ).comap ρ))
    (ψ₁ h_step_hyp_16720 : V₁ ⟶ P₁) (hψ₁ : ψ₁ ≫ π = ρ ≫ ψ) (h_step_hyp_40308 : h_step_hyp_16720 ≫ π = ρ ≫ ψ')
    (𝔟 : V.IdealSheafData) (h_step_hyp_48690 : 𝔟.subschemeι ≫ ψ = 𝔟.subschemeι ≫ ψ')
    (h_ideal_hyp_32 : V₁.IdealSheafData) (hfac : (Z.comap ψ).comap ρ * h_ideal_hyp_32 = 𝔟.comap ρ)
    (U : P.Opens) (hU : IsAffineOpen U) (O : V₁.Opens)
    (hO : O ≤ (Opens.map (ρ ≫ ψ).base).obj U)
    (h_eq_hyp_4800 : O ≤ (Opens.map (ρ ≫ ψ').base).obj U) :
    (h_ideal_hyp_32.comap O.ι).subschemeι ≫ O.ι ≫ ψ₁ = (h_ideal_hyp_32.comap O.ι).subschemeι ≫ O.ι ≫ h_step_hyp_16720 := by
  obtain ⟨R, hR, ⟨e⟩⟩ := SchemeSchemeStruct4 hU
  let _ : CommRing R := hR
  have hres : (ρ ≫ ψ).resLE U O hO ≫ U.ι = O.ι ≫ (ρ ≫ ψ) := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_step_hyp_14118 : (ρ ≫ ψ').resLE U O h_eq_hyp_4800 ≫ U.ι = O.ι ≫ (ρ ≫ ψ') := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_step_hyp_5392 : SchemesCurvesNs742 (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) :=
    (hπ.schemes_curves_prop_of_ideal_scheme_lem_8 U.ι).schemes_curves_prop_of_ideal_scheme_lem_250 e
  have h_eq_hyp_5490 : ∀ (χ : V ⟶ P) (hχ : O ≤ (Opens.map (ρ ≫ χ).base).obj U),
      ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ χ).resLE U O hχ ≫ e.hom)
        = ((Z.comap χ).comap ρ).comap O.ι := by
    intro χ hχ
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp [Scheme.Hom.resLE_comp_ι]
  have h_step_hyp_48862 : SchemesCurvesNs714 (((Z.comap U.ι).comap e.inv).comap
      ((ρ ≫ ψ).resLE U O hO ≫ e.hom)) := by
    rw [h_eq_hyp_5490 ψ hO]
    exact h_step_hyp_53988.schemes_curves_prop_of_ideal_scheme_lem_424 O.ι
  have h_step_hyp_28092 : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ').resLE U O h_eq_hyp_4800 ≫ e.hom) := by
    rw [h_eq_hyp_5490 ψ hO, h_eq_hyp_5490 ψ' h_eq_hyp_4800, IsConvexMeasureExistsPred82]
  have h_step_hyp_936 : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      * h_ideal_hyp_32.comap O.ι = (𝔟.comap ρ).comap O.ι := by
    rw [h_eq_hyp_5490 ψ hO, ← schemes_curves_eq_of_ideal_scheme_lem_750 O.ι, hfac]
  have h_step_hyp_32520 : ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ').resLE U O h_eq_hyp_4800 ≫ e.hom) := by
    have core_arithmetic_prop_lem_2390 := schemes_curves_eq_of_ideal_scheme_lem_732 ρ ψ ψ' 𝔟 h_step_hyp_48690
    have core_arithmetic_prop_lem_2588 := schemes_curves_eq_of_ideal_scheme_lem_732 O.ι (ρ ≫ ψ) (ρ ≫ ψ') (𝔟.comap ρ) core_arithmetic_prop_lem_2390
    have step3 : (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ).resLE U O hO) ≫ U.ι
        = (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ').resLE U O h_eq_hyp_4800) ≫ U.ι := by
      rw [Category.assoc, Category.assoc, hres, h_step_hyp_14118]
      exact core_arithmetic_prop_lem_2588
    have step4 := schemes_curves_eq_of_scheme_lem_270 U step3
    rw [← Category.assoc, ← Category.assoc, step4]
  have h_diff_on_diff_eventually_hyp : (O.ι ≫ ψ₁) ≫ π = (ρ ≫ ψ).resLE U O hO ≫ U.ι := by
    rw [hres, Category.assoc, hψ₁]
  have h_eq_hyp_2532 : (O.ι ≫ h_step_hyp_16720) ≫ π = (ρ ≫ ψ').resLE U O h_eq_hyp_4800 ≫ U.ι := by
    rw [h_step_hyp_14118, Category.assoc, h_step_hyp_40308]
  have hh : Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_diff_on_diff_eventually_hyp
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ).resLE U O hO ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have hh' : Limits.pullback.lift (O.ι ≫ h_step_hyp_16720) ((ρ ≫ ψ').resLE U O h_eq_hyp_4800) h_eq_hyp_2532
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ').resLE U O h_eq_hyp_4800 ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have key := schemes_curves_prop_of_ideal_scheme_lem_116 (R := R)
    (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) h_step_hyp_5392
    ((ρ ≫ ψ).resLE U O hO ≫ e.hom) ((ρ ≫ ψ').resLE U O h_eq_hyp_4800 ≫ e.hom)
    ((𝔟.comap ρ).comap O.ι) (h_ideal_hyp_32.comap O.ι) h_step_hyp_32520 h_step_hyp_28092 h_step_hyp_48862 h_step_hyp_936
    (Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_diff_on_diff_eventually_hyp)
    (Limits.pullback.lift (O.ι ≫ h_step_hyp_16720) ((ρ ≫ ψ').resLE U O h_eq_hyp_4800) h_eq_hyp_2532) hh hh'
  have hfin := congrArg (fun m => m ≫ Limits.pullback.fst π U.ι) key
  simpa only [Category.assoc, Limits.pullback.lift_fst] using hfin

private theorem scheme_eq_of_ideal_lem_44 {T : Scheme.{u}} (c : T.IdealSheafData)
    (O : T.Opens) :
    ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ (c.comap O.ι).subscheme,
      k ≫ (c.comap O.ι).subschemeι ≫ O.ι = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := by
  obtain ⟨s, hs⟩ : ∃ s : Limits.pullback O.ι c.subschemeι ⟶ (c.comap O.ι).subscheme,
      s ≫ (c.comap O.ι).subschemeι = Limits.pullback.fst O.ι c.subschemeι :=
    ⟨(c.comapIso O.ι).inv, Scheme.IdealSheafData.comapIso_inv_subschemeι c O.ι⟩
  have hres : c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := Scheme.Hom.resLE_comp_ι _ _
  obtain ⟨k, hk⟩ : ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ Limits.pullback O.ι c.subschemeι,
      k ≫ Limits.pullback.fst O.ι c.subschemeι
        = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl :=
    ⟨Limits.pullback.lift _ _ hres, Limits.pullback.lift_fst _ _ _⟩
  refine ⟨k ≫ s, ?_⟩
  calc (k ≫ s) ≫ (c.comap O.ι).subschemeι ≫ O.ι
      = k ≫ (s ≫ (c.comap O.ι).subschemeι) ≫ O.ι := by simp only [Category.assoc]
    _ = k ≫ Limits.pullback.fst O.ι c.subschemeι ≫ O.ι := by rw [hs]
    _ = (k ≫ Limits.pullback.fst O.ι c.subschemeι) ≫ O.ι := by rw [Category.assoc]
    _ = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := hres

private theorem schemes_curves_eq_of_ideal_scheme_lem_1018 {T Y : Scheme.{u}} (c : T.IdealSheafData) (O : T.Opens)
    (f' g' : T ⟶ Y)
    (core_arithmetic_eq_lem_23628 : (c.comap O.ι).subschemeι ≫ O.ι ≫ f' = (c.comap O.ι).subschemeι ≫ O.ι ≫ g') :
    (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
  obtain ⟨k, hk⟩ := scheme_eq_of_ideal_lem_44 c O
  calc (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ f' := by rw [Category.assoc]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ f' := by rw [hk]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ f') := by
        rw [Category.assoc, Category.assoc]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ g') := by rw [core_arithmetic_eq_lem_23628]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ g' := by
        rw [Category.assoc, Category.assoc]
    _ = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ g' := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by rw [Category.assoc]

theorem schemes_curves_eq_lem_1486 : IsIdealSchemeEqPred8.{u} := by
  intro X Y S T π Z hπ f g hfg ρ hρ f' g' hf' hg' a h_step_hyp_48690 c hc
  have h_deriv_dvd_hyp : c.subschemeι ≫ ρ ≫ f = c.subschemeι ≫ ρ ≫ g :=
    schemes_curves_eq_of_ideal_scheme_lem_466 ρ f g a h_step_hyp_48690 ((Z.comap f).comap ρ) c hc
  have main : ∀ x : ↥(c.subscheme), ∃ O : T.Opens, c.subschemeι.base x ∈ O ∧
      (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
        = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
    intro x
    have matrix_linear_exists_lem_288 : (ρ ≫ f).base (c.subschemeι.base x)
        = (ρ ≫ g).base (c.subschemeι.base x) := by
      have h := congrArg (fun m : c.subscheme ⟶ X => m.base x) h_deriv_dvd_hyp
      simpa using h
    obtain ⟨U, hxU, hU⟩ := X.schemes_curves_mem_of_scheme_lem_38 ((ρ ≫ f).base (c.subschemeι.base x))
    refine ⟨(Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U, ⟨hxU, ?_⟩, ?_⟩
    · show (ρ ≫ g).base (c.subschemeι.base x) ∈ U
      rw [← matrix_linear_exists_lem_288]
      exact hxU
    · refine schemes_curves_eq_of_ideal_scheme_lem_1018 c _ f' g' ?_
      exact schemes_curves_prop_of_ideal_scheme_lem_464 π Z hπ f g hfg ρ hρ.1 f' g' hf' hg' a h_step_hyp_48690
        c hc U hU ((Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U)
        inf_le_left inf_le_right
  choose complexAnalyticDef_96 h_mvpoly_poly_eq_hyp_16 h_step_hyp_35576 using main
  refine schemes_curves_eq_of_scheme_lem_1140 (fun x : ↥(c.subscheme) => c.subschemeι ⁻¹ᵁ (complexAnalyticDef_96 x)) ?_ _ _ h_step_hyp_35576
  intro y
  exact ⟨y, h_mvpoly_poly_eq_hyp_16 y⟩

end SchemesCurvesNs936

end
