import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves240
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart11
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_closed_lem_26 {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem schemes_curves_prop_of_closed_scheme_lem_24 {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := schemes_curves_eq_of_ideal_closed_lem_26 i (Scheme.Hom.ker i) rfl
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := schemes_curves_eq_of_ideal_closed_lem_26 i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [matrix_linear_eq_zero_lem_1192, Category.comp_id]⟩
  have h2 := schemes_curves_prop_of_ideal_scheme_lem_360 (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ idealSchemeDef_24 (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev schemesCurvesDef_398 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) :
    (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (schemesCurvesDef_216 k M p).base).obj U

theorem schemes_curves_subset_lem_4 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ schemesCurvesDef_814 k M p) ⊆ Set.range ⇑(schemesCurvesDef_398 k M p U).ι := by
  have hcomp : (U.ι ≫ schemesCurvesDef_814 k M p) ≫ schemesCurvesDef_216 k M p = U.ι := by
    rw [Category.assoc, schemes_curves_eq_lem_2646, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (schemesCurvesDef_216 k M p) ((U.ι ≫ schemesCurvesDef_814 k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ schemesCurvesDef_814 k M p) x ∈ schemesCurvesDef_398 k M p U := by
    show (schemesCurvesDef_216 k M p) ((U.ι ≫ schemesCurvesDef_814 k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ schemesCurvesDef_814 k M p) x, hmem⟩, rfl⟩

private theorem schemes_curves_exists_lem_142 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (schemesCurvesDef_398 k M p U).ι = U.ι ≫ schemesCurvesDef_814 k M p ∧
      z ≫ (schemesCurvesDef_216 k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (schemesCurvesDef_398 k M p U).ι (U.ι ≫ schemesCurvesDef_814 k M p)
        (schemes_curves_subset_lem_4 k M p U) ≫ (schemesCurvesDef_216 k M p ⁻¹ᵁ U).ι =
      U.ι ≫ schemesCurvesDef_814 k M p :=
    IsOpenImmersion.lift_fac (schemesCurvesDef_398 k M p U).ι (U.ι ≫ schemesCurvesDef_814 k M p)
      (schemes_curves_subset_lem_4 k M p U)
  refine ⟨IsOpenImmersion.lift (schemesCurvesDef_398 k M p U).ι (U.ι ≫ schemesCurvesDef_814 k M p)
      (schemes_curves_subset_lem_4 k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, schemes_curves_eq_lem_2646, Category.comp_id]

def schemesCurvesDef_314 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) :=
  (schemes_curves_exists_lem_142 k M p U).choose

@[simp]
theorem schemes_curves_eq_lem_2514 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) :
    schemesCurvesDef_314 k M p U ≫ (schemesCurvesDef_398 k M p U).ι = U.ι ≫ schemesCurvesDef_814 k M p :=
  (schemes_curves_exists_lem_142 k M p U).choose_spec.1

@[simp]
theorem schemes_curves_eq_of_scheme_lem_936 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    schemesCurvesDef_314 k M p U ≫ (schemesCurvesDef_398 k M p U).ι ≫ g = U.ι ≫ schemesCurvesDef_814 k M p ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_2514, Category.assoc]

@[simp]
theorem schemes_curves_dvd_lem_6 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) :
    schemesCurvesDef_314 k M p U ≫ (schemesCurvesDef_216 k M p ∣_ U) = 𝟙 _ :=
  (schemes_curves_exists_lem_142 k M p U).choose_spec.2

@[simp]
theorem schemes_curves_dvd_of_scheme_lem_4 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    schemesCurvesDef_314 k M p U ≫ (schemesCurvesDef_216 k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, schemes_curves_dvd_lem_6, Category.id_comp]

theorem schemes_curves_prop_lem_430 (k : Type u) [Field k] (M p c : ℕ)
    (U : (schemeDef_222 k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ schemeDef_222 k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) :
    IsPullback (schemesCurvesDef_314 k M p U) q (schemeSchemeDef_40 k M p c U q) (schemesCurvesDef_814 k c p) := by
  have hcomm : schemesCurvesDef_314 k M p U ≫ schemeSchemeDef_40 k M p c U q = q ≫ schemesCurvesDef_814 k c p := by
    refine (schemes_curves_prop_lem_870 k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← schemes_curves_eq_of_scheme_lem_1172 k M p c U q hq]
      simp
    · rw [Category.assoc, schemes_curves_eq_of_scheme_lem_632, schemes_curves_eq_of_scheme_lem_936,
        schemes_curves_eq_lem_2604, Category.assoc, schemes_curves_eq_lem_2604,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (schemesCurvesDef_314 k M p U ≫ (schemesCurvesDef_216 k M p ∣_ U)) q q
      (schemesCurvesDef_814 k c p ≫ schemesCurvesDef_216 k c p) := by
    rw [schemes_curves_dvd_lem_6, schemes_curves_eq_lem_2646]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (schemes_curves_prop_of_scheme_lem_58 k M p c U q hq).flip

private theorem schemes_curves_eq_of_scheme_lem_940 {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ schemeDef_222 k n) (i : n) :
    schemeDef_82 (a ≫ g) i = a.appTop (schemeDef_82 g i) := rfl

theorem schemes_curves_eq_of_scheme_lem_1168 (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, schemeDef_82 a ⟨Sum.inr j⟩ = 0) :
    a ≫ schemesCurvesDef_216 k M p ≫ schemesCurvesDef_814 k M p = a := by
  have val_fld_1804 : (a ≫ schemesCurvesDef_216 k M p ≫ schemesCurvesDef_814 k M p) ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, schemes_curves_eq_lem_706, schemes_curves_eq_lem_4108]
  have h_step_hyp_46074 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      schemeDef_82 (a ≫ schemesCurvesDef_216 k M p ≫ schemesCurvesDef_814 k M p) i = schemeDef_82 a i := by
    rintro ⟨i | j⟩
    · rw [schemes_curves_eq_of_scheme_lem_940, schemes_curves_eq_of_scheme_lem_940,
        schemes_curves_eq_lem_3332, schemes_curves_eq_lem_2366, schemes_curves_eq_of_scheme_lem_966]
    · rw [schemes_curves_eq_of_scheme_lem_940, schemes_curves_eq_of_scheme_lem_940,
        schemes_curves_eq_zero_lem_172, ha j]
      simp
  exact AffineSpace.hom_ext val_fld_1804 h_step_hyp_46074

def schemesCurvesDef_370 (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem schemes_curves_eq_lem_1774 (c p : ℕ) (i : Fin c) :
    schemesCurvesDef_370.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem schemes_curves_eq_lem_650 (c p : ℕ) (j : Fin p) :
    schemesCurvesDef_370.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem schemes_curves_eq_lem_1890 (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    schemeDef_82 (schemesCurvesDef_128 e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [schemeDef_82]

theorem schemes_curves_eq_lem_3440 (k : Type u) [Field k] (c p : ℕ) :
    schemesCurvesDef_240 k c ≫ schemesCurvesDef_814 k c p ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom =
      schemesCurvesDef_240 k (c + p) := by
  refine schemes_curves_eq_lem_368 k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = schemesCurvesDef_370.{u} c p j :=
      ⟨(schemesCurvesDef_370.{u} c p).symm i, ((schemesCurvesDef_370.{u} c p).apply_symm_apply i).symm⟩
    have h1 : schemeDef_82 (schemesCurvesDef_814 k c p ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom)
          (schemesCurvesDef_370.{u} c p j) = schemeDef_82 (schemesCurvesDef_814 k c p) j := by
      rw [schemes_curves_eq_of_scheme_lem_940, schemes_curves_eq_lem_1890,
        Equiv.symm_apply_apply, schemes_curves_eq_of_scheme_lem_966]
    rw [schemes_curves_eq_of_scheme_lem_940, h1]
    obtain ⟨a | b⟩ := j
    · rw [schemes_curves_eq_lem_3332]
      exact scheme_eq_zero_lem_6 k c (ULift.up a)
    · rw [schemes_curves_eq_zero_lem_172]
      simp

theorem scheme_eq_lem_136 (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (schemesCurvesDef_240 k c ≫ schemesCurvesDef_814 k c p) =
      (idealDef_246 k (c + p) Finset.univ).comap
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (schemesCurvesDef_240 k c ≫ schemesCurvesDef_814 k c p) (schemesCurvesDef_240 k (c + p))
      (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          schemes_curves_eq_lem_3440 k c p]⟩
  have h1 := schemes_curves_eq_of_scheme_lem_1090 hsq
  rw [scheme_eq_lem_218] at h1
  exact h1

namespace SchemesCurvesNs408

private theorem scheme_eq_of_closed_lem {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem schemes_curves_prop_of_closed_scheme_lem_4 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) ρ c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ schemesCurvesDef_814 k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, h_step_hyp_41700, h_step_hyp_49182, det_exists_lem_30⟩ := h x
  have : AlgebraicGeometry.Smooth q := h_step_hyp_41700
  have h_step_hyp_48420 : (Scheme.Hom.ker ρ).comap U.ι = (idealDef_246 k c Finset.univ).comap q := det_exists_lem_30
  have hs : IsPullback (schemesCurvesDef_314 k M p U ≫ (schemesCurvesDef_216 k M p ∣_ U)) U.ι U.ι
      (schemesCurvesDef_814 k M p ≫ schemesCurvesDef_216 k M p) := by
    rw [schemes_curves_dvd_lem_6, schemes_curves_eq_lem_2646]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (schemesCurvesDef_314 k M p U) U.ι (schemesCurvesDef_398 k M p U).ι (schemesCurvesDef_814 k M p) :=
    IsPullback.of_right hs (schemes_curves_eq_lem_2514 k M p U)
      (isPullback_morphismRestrict (schemesCurvesDef_216 k M p) U)
  obtain ⟨a₀, hB⟩ := schemes_curves_prop_of_closed_scheme_lem_24 ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have val_fld_3716 := hB.flip.paste_horiz hA
  have val_fld_2436 : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (schemesCurvesDef_240 k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, scheme_eq_lem_218]
    exact h_step_hyp_48420
  obtain ⟨c₁, hC⟩ := schemes_curves_prop_of_closed_scheme_lem_24 (schemesCurvesDef_240 k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q val_fld_2436
  have val_fld_2744 := hC.flip.paste_horiz (schemes_curves_prop_lem_430 k M p c U q h_step_hyp_49182)
  have h_step_hyp_24112 : IsPullback (𝟙 (schemesCurvesDef_398 k M p U).toScheme) (schemeSchemeDef_40 k M p c U q)
      (schemeSchemeDef_40 k M p c U q ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom)
      (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have h_step_hyp_18358 : (schemesCurvesDef_240 k c ≫ schemesCurvesDef_814 k c p) ≫
      (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom =
      schemesCurvesDef_240 k (c + p) := by
    rw [Category.assoc, schemes_curves_eq_lem_3440]
  have h_le_hyp_12332 := val_fld_2744.paste_horiz h_step_hyp_24112
  rw [Category.comp_id, h_step_hyp_18358] at h_le_hyp_12332
  refine ⟨schemesCurvesDef_398 k M p U, ?_, schemeSchemeDef_40 k M p c U q ≫
      (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (schemesCurvesDef_216 k M p) ((ρ ≫ schemesCurvesDef_814 k M p) x) ∈ U
    have hx1 : (schemesCurvesDef_216 k M p) ((ρ ≫ schemesCurvesDef_814 k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ schemesCurvesDef_814 k M p) ≫ schemesCurvesDef_216 k M p = ρ by
          rw [Category.assoc, schemes_curves_eq_lem_2646, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (schemeSchemeDef_40 k M p c U q) :=
      schemes_curves_prop_of_scheme_lem_754 polynomial_rings_eq_of_mvpoly_poly_lem_560 k M p c U q h_step_hyp_49182
    infer_instance
  · rw [Category.assoc, schemes_curves_eq_lem_3318, schemes_curves_eq_of_scheme_lem_1002]
  · show (Scheme.Hom.ker (ρ ≫ schemesCurvesDef_814 k M p)).comap (schemesCurvesDef_398 k M p U).ι =
      (idealDef_246 k (c + p) Finset.univ).comap (schemeSchemeDef_40 k M p c U q ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← scheme_eq_of_closed_lem (ρ ≫ schemesCurvesDef_814 k M p)
        (schemesCurvesDef_398 k M p U).ι _ _ val_fld_3716.flip,
      scheme_eq_of_closed_lem (schemesCurvesDef_240 k (c + p))
        (schemeSchemeDef_40 k M p c U q ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ h_le_hyp_12332.flip,
      scheme_eq_lem_218]

theorem schemes_curves_prop_of_closed_scheme_lem_84 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) ρ c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ schemesCurvesDef_814 k M p ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := schemes_curves_prop_of_closed_scheme_lem_4 polynomial_rings_eq_of_mvpoly_poly_lem_560 k ρ p h
  have h2 := h1.schemes_curves_prop_of_closed_scheme_lem_64
    (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M p) (Spec (CommRingCat.of k)))
    (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + p))))
    (schemes_curves_eq_lem_3318 k (schemesCurvesDef_370.{u} M p))
  rwa [Category.assoc] at h2

end SchemesCurvesNs408

end SchemesCurvesNs936

end
