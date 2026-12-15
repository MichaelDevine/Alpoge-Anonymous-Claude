import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart77
import Reductions.SchemesCurves.SchemesCurvesNs936BasicIdealScheme64
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart49
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs444

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  {S S' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492}

private theorem schemes_curves_iff_of_cont_lem {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have h_step_hyp_5788 : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have h_step_hyp_8934 : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have h_step_hyp_6472 : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro val_fld_5594
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := val_fld_5594
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨h_step_hyp_5788 C hC.1, ?_⟩
    intro t ht hsub
    have h_step_hyp_7400 : f '' C ⊆ t := hsub
    have h_le_hyp_604 : C ⊆ g '' t := fun x hx => ⟨f x, h_step_hyp_7400 ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (h_step_hyp_8934 t ht) h_le_hyp_604
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro val_fld_5594
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := val_fld_5594
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := h_step_hyp_8934 _ hC.1
      rwa [h_step_hyp_6472] at h1
    · intro t ht hsub
      have h_step_hyp_7400 : C ⊆ t := hsub
      have h_subset_hyp_252 : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, h_step_hyp_7400 hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (h_step_hyp_5788 t ht) h_subset_hyp_252
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have h_step_hyp_46890 : x' = x := hinj hxx
      rwa [← h_step_hyp_46890]

theorem schemes_curves_iff_lem_222 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef)
    (C : Set ↥(S.schemeDef_268 i)) :
    C ∈ S.IsSuppAbsIffPred2 i ↔
      ⇑((P.schemesCurvesDef_740 i hi.le).hom) '' C ∈ S'.IsSuppAbsIffPred2 i := by
  have hgf : ∀ x : ↥(S.schemeDef_268 i),
      ((P.schemesCurvesDef_740 i hi.le).inv).base (((P.schemesCurvesDef_740 i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.schemesCurvesDef_740 i hi.le) x
  have hfg : ∀ y : ↥(S'.schemeDef_268 i),
      ((P.schemesCurvesDef_740 i hi.le).hom).base (((P.schemesCurvesDef_740 i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.schemesCurvesDef_740 i hi.le) y
  have hcomm : ∀ x : ↥(S.schemeDef_268 i),
      (S'.IsSchemesCurvesLePred14 i).base (((P.schemesCurvesDef_740 i hi.le).hom).base x)
        = (P.matrixDef_676 i hi.le).base ((S.IsSchemesCurvesLePred14 i).base x) := fun x =>
    congrArg (fun g : S.schemeDef_268 i ⟶ S'.artinGaloisDef_40 i => g.base x)
      (P.schemes_curves_eq_lem_2328 i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.matrixDef_676 i hi.le)).injective
  have hsupp := P.supp_eq_lem_64 i hi
  simp only [SchemesCurvesNs560.supp_iff_lem_74]
  refine and_congr (schemes_curves_iff_of_cont_lem (⇑((P.schemesCurvesDef_740 i hi.le).hom))
    (⇑((P.schemesCurvesDef_740 i hi.le).inv)) (P.schemesCurvesDef_740 i hi.le).hom.base.hom.continuous
    (P.schemesCurvesDef_740 i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.IsSchemesCurvesLePred14 i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.IsSchemesCurvesLePred14 i).base (((P.schemesCurvesDef_740 i hi.le).hom).base x)
        ∈ ((S'.idealDef_184 i).support : Set ↥(S'.artinGaloisDef_40 i)) :=
      h ⟨((P.schemesCurvesDef_740 i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, h_eq_hyp_9176⟩ := hmem
    have h_step_hyp_9882 : (P.matrixDef_676 i hi.le).base w
        = (P.matrixDef_676 i hi.le).base ((S.IsSchemesCurvesLePred14 i).base x) := h_eq_hyp_9176.trans (hcomm x)
    have hwx : w = (S.IsSchemesCurvesLePred14 i).base x := hinj h_step_hyp_9882
    rwa [hwx] at hw

private theorem schemes_curves_eq_of_surj_lem_4 {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, h_step_hyp_36306⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, h_step_hyp_36306, rfl⟩⟩

theorem schemes_curves_eq_lem_2810 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    S'.schemesCurvesDef_544 i = ⇑((P.schemesCurvesDef_740 i hi.le).hom) '' S.schemesCurvesDef_544 i := by
  have hsurj : Function.Surjective ⇑((P.schemesCurvesDef_740 i hi.le).hom) :=
    (Scheme.homeoOfIso (P.schemesCurvesDef_740 i hi.le)).surjective
  rw [S'.closed_eq_lem_30 i, S.closed_eq_lem_30 i]
  exact schemes_curves_eq_of_surj_lem_4 _ hsurj _ _
    (fun C => P.schemes_curves_iff_lem_222 i hi C)

private theorem schemes_curves_eq_of_scheme_lem_192 {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem schemes_curves_eq_lem_2788 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    S'.schemesCurvesDef_544 i = ⇑((P.schemesCurvesDef_740 i hi.le).inv) ⁻¹' S.schemesCurvesDef_544 i :=
  (P.schemes_curves_eq_lem_2810 i hi).trans
    (schemes_curves_eq_of_scheme_lem_192 (P.schemesCurvesDef_740 i hi.le) (S.schemesCurvesDef_544 i))

theorem schemes_curves_eq_lem_2498 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    ⇑((P.schemesCurvesDef_740 i hi.le).hom) ⁻¹' S'.schemesCurvesDef_544 i = S.schemesCurvesDef_544 i := by
  rw [P.schemes_curves_eq_lem_2810 i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.schemesCurvesDef_740 i hi.le)).injective

theorem schemes_curves_eq_lem_1914 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i)) =
      ⇑((P.schemesCurvesDef_740 i hi.le).hom) '' (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)) := by
  have h1 : (↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i)) = closure (S'.schemesCurvesDef_544 i) := rfl
  have h2 : (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)) = closure (S.schemesCurvesDef_544 i) := rfl
  rw [h1, h2, P.schemes_curves_eq_lem_2810 i hi]
  exact ((Scheme.homeoOfIso (P.schemesCurvesDef_740 i hi.le)).image_closure (S.schemesCurvesDef_544 i)).symm

theorem schemes_curves_eq_lem_2414 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    ⇑((P.schemesCurvesDef_740 i hi.le).hom) ⁻¹' (↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i)) =
      (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)) := by
  rw [P.schemes_curves_eq_lem_1914 i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.schemesCurvesDef_740 i hi.le)).injective

theorem schemes_curves_eq_lem_364 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.mvpolyPolySuppDef) :
    (S'.idealSchemeDef_72 i).comap (P.schemesCurvesDef_740 i hi.le).hom = S.idealSchemeDef_72 i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_268 i) :=
    S'.schemes_curves_prop_lem_1428 i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1428 i (P.closed_le_lem hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.schemeDef_268 i) :=
    S'.schemes_curves_prop_lem_492 i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_492 i (P.closed_le_lem hi.le)
  have hfl : AlgebraicGeometry.Flat (P.schemesCurvesDef_740 i hi.le).hom := inferInstance
  have hS : S'.IsSuppAbsIffPred2 i ⊆ irreducibleComponents ↥(S'.schemeDef_268 i) :=
    fun C hC => ((S'.supp_iff_lem_74 i C).mp hC).1
  have IsConvexMeasureExistsPred82 : (↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i)) = ⋃₀ (S'.IsSuppAbsIffPred2 i) :=
    (S'.schemes_curves_eq_lem_754 i).trans (S'.closed_eq_lem_30 i)
  have hZ' : (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)) =
      ⇑((P.schemesCurvesDef_740 i hi.le).hom).base ⁻¹' (⋃₀ (S'.IsSuppAbsIffPred2 i)) := by
    rw [← IsConvexMeasureExistsPred82]
    exact (P.schemes_curves_eq_lem_2414 i hi).symm
  rw [S'.ideal_scheme_eq_lem_64 i, S.ideal_scheme_eq_lem_64 i]
  exact ideal_scheme_eq_lem_80 (P.schemesCurvesDef_740 i hi.le).hom hS IsConvexMeasureExistsPred82 hZ'

private theorem schemes_curves_eq_of_ideal_scheme_lem_312 {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem schemes_curves_eq_lem_2930 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.mvpolyPolySuppDef) :
    ∃ e : S.schemeDef_120 i ≅ S'.schemeDef_120 i,
      e.hom ≫ S'.schemesCurvesDef_642 i = S.schemesCurvesDef_642 i ≫ (P.schemesCurvesDef_740 i hi.le).hom := by
  exact schemes_curves_eq_of_ideal_scheme_lem_312 (P.schemesCurvesDef_740 i hi.le) (S.idealSchemeDef_72 i)
    (S'.idealSchemeDef_72 i) (P.schemes_curves_eq_lem_364 i hi)

def schemesCurvesDef_604 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.mvpolyPolySuppDef) : S.schemeDef_120 i ≅ S'.schemeDef_120 i :=
  (P.schemes_curves_eq_lem_2930 i hi).choose

@[reassoc]
theorem schemes_curves_eq_lem_3624 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_604 i hi).hom ≫ S'.schemesCurvesDef_642 i = S.schemesCurvesDef_642 i ≫ (P.schemesCurvesDef_740 i hi.le).hom :=
  (P.schemes_curves_eq_lem_2930 i hi).choose_spec

theorem schemes_curves_eq_lem_122 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_740 i hi.le).hom ⁻¹ᵁ (S'.schemesCurvesDef_792 i) = S.schemesCurvesDef_792 i := by
  have h : ⇑((P.schemesCurvesDef_740 i hi.le).hom) ⁻¹' (↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i)) =
      (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)) := P.schemes_curves_eq_lem_2414 i hi
  have h2 : ⇑((P.schemesCurvesDef_740 i hi.le).hom) ⁻¹'
      ((↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i))ᶜ) =
      ((↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem schemes_curves_eq_lem_940 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (↑(S'.schemesCurvesDef_792 i) : Set ↥(S'.schemeDef_268 i)) =
      ⇑((P.schemesCurvesDef_740 i hi.le).hom) '' (↑(S.schemesCurvesDef_792 i) : Set ↥(S.schemeDef_268 i)) := by
  have key : (↑(S'.schemesCurvesDef_344 i) : Set ↥(S'.schemeDef_268 i)) =
      ⇑((P.schemesCurvesDef_740 i hi.le).inv) ⁻¹' (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)) :=
    (P.schemes_curves_eq_lem_1914 i hi).trans
      (schemes_curves_eq_of_scheme_lem_192 (P.schemesCurvesDef_740 i hi.le)
        (↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i)))
  rw [S'.schemes_curves_eq_lem_2500 i, S.schemes_curves_eq_lem_2500 i, key,
    schemes_curves_eq_of_scheme_lem_192 (P.schemesCurvesDef_740 i hi.le)
      ((↑(S.schemesCurvesDef_344 i) : Set ↥(S.schemeDef_268 i))ᶜ),
    Set.preimage_compl]

theorem schemes_curves_eq_lem_1808 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (S'.idealDef_92 i).comap (P.schemesCurvesDef_740 i hi.le).hom = S.idealDef_92 i := by
  have mvpoly_poly_coeff_eq_lem_106 : S'.idealDef_184 i = (S.idealDef_184 i).map (P.matrixDef_676 i hi.le) := by
    rw [P.val_fld_2566 i hi, schemes_curves_eq_of_ideal_scheme_lem_308]
  simp only [SchemesCurvesNs560.schemes_curves_eq_lem_4096]
  rw [← Scheme.IdealSheafData.comap_comp, P.schemes_curves_eq_lem_2328 i hi.le,
    Scheme.IdealSheafData.comap_comp, mvpoly_poly_coeff_eq_lem_106, schemes_curves_eq_of_ideal_closed_lem_22]

private theorem scheme_eq_lem_142 {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have h_mem_hyp_1448 : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have h_mem_hyp_846 : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact h_mem_hyp_1448 _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine h_mem_hyp_846 _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem schemes_curves_eq_lem_2260 (P : SchemesCurvesNs444 S S') (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (S'.idealSchemeDef_58 i).comap (P.schemesCurvesDef_740 i hi.le).hom = S.idealSchemeDef_58 i := by
  have h_le_hyp_13498 : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_268 i) :=
    S'.schemes_curves_prop_lem_1428 i hi.le
  have h_ne_zero_hyp_902 : TopologicalSpace.NoetherianSpace ↥((S'.schemesCurvesDef_792 i).toScheme) :=
    scheme_prop_lem_44 (S'.schemeDef_268 i) (S'.schemesCurvesDef_792 i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.schemesCurvesDef_792 i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.schemesCurvesDef_740 i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, h_step_hyp_23174⟩ := scheme_eq_lem_142 (P.schemesCurvesDef_740 i hi.le) (S.schemesCurvesDef_792 i)
    (S'.schemesCurvesDef_792 i) (P.schemes_curves_eq_lem_122 i hi)
  have := hψ
  have H : IsPullback ψ (S.schemesCurvesDef_792 i).ι (S'.schemesCurvesDef_792 i).ι (P.schemesCurvesDef_740 i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨h_step_hyp_23174⟩
  have key := schemes_curves_eq_of_ideal_scheme_lem_1066 H
    ((S'.idealDef_92 i).comap (S'.schemesCurvesDef_792 i).ι)
  have hW : ((S'.idealDef_92 i).comap (S'.schemesCurvesDef_792 i).ι).comap ψ
      = (S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, h_step_hyp_23174, Scheme.IdealSheafData.comap_comp,
      P.schemes_curves_eq_lem_1808 i hi]
  rw [hW] at key
  have hS' : S'.idealSchemeDef_58 i
      = ((S'.idealDef_92 i).comap (S'.schemesCurvesDef_792 i).ι).map (S'.schemesCurvesDef_792 i).ι :=
    (S'.scheme_eq_lem_4 i).trans (scheme_eq_of_ideal_lem_12 _ _).symm
  have hS : S.idealSchemeDef_58 i
      = ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).map (S.schemesCurvesDef_792 i).ι :=
    (S.scheme_eq_lem_4 i).trans (scheme_eq_of_ideal_lem_12 _ _).symm
  rw [hS', hS]
  exact key

end SchemesCurvesNs444

end SchemesCurvesNs936

end
