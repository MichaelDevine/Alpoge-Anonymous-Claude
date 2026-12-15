import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs406
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart49
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_222 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have det_exists_lem_30 : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, h_step_hyp_42652⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ det_exists_lem_30.ge, IsClosedImmersion.lift_fac _ _ det_exists_lem_30.ge⟩
  obtain ⟨v, h_step_hyp_16912⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ det_exists_lem_30.le, IsClosedImmersion.lift_fac _ _ det_exists_lem_30.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, h_step_hyp_16912, h_step_hyp_42652, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, h_step_hyp_42652, h_step_hyp_16912, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h_step_hyp_42652]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) h_step_hyp_42652 rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_hyp_28916 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_28916]

namespace SchemesCurvesNs560

theorem schemes_curves_prop_lem_1428 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) := by
  have : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i) := S.schemes_curves_prop_lem_1424 i hi
  exact S.schemes_curves_prop_lem_1030 i inferInstance

theorem schemes_curves_prop_lem_492 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) : AlgebraicGeometry.IsReduced (S.schemeDef_268 i) :=
  S.schemes_curves_prop_lem_1004 (fun j hj => S.schemes_curves_prop_lem_1424 j hj) i hi

end SchemesCurvesNs560

namespace SchemesCurvesNs406

variable {S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492} {S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916}

theorem supp_iff_lem_64 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef)
    (y : ↥(S'.schemeDef_268 j)) :
    (S'.IsSchemesCurvesLePred14 j) y ∈ (↑(S'.idealDef_184 j).support : Set ↥(S'.artinGaloisDef_40 j)) ↔
      (S.IsSchemesCurvesLePred14 (F.reindex j)) ((F.schemesCurvesDef_54 j hj.le) y) ∈
        (↑(S.idealDef_184 (F.reindex j)).support : Set ↥(S.artinGaloisDef_40 (F.reindex j))) := by
  have hcomp : (S.IsSchemesCurvesLePred14 (F.reindex j)) ((F.schemesCurvesDef_54 j hj.le) y)
      = (F.matrixDef_676 j hj.le) ((S'.IsSchemesCurvesLePred14 j) y) :=
    congrArg (fun f : S'.schemeDef_268 j ⟶ S.artinGaloisDef_40 (F.reindex j) => f y)
      (F.schemes_curves_eq_lem_1564 j hj.le)
  rw [F.center_eq j hj, SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem, Set.mem_preimage, hcomp]

theorem schemes_curves_eq_lem_1706 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    S'.schemesCurvesDef_544 j =
      (fun x : ↥(S'.schemeDef_268 j) => (F.schemesCurvesDef_54 j hj.le) x) ⁻¹'
        S.schemesCurvesDef_544 (F.reindex j) := by
  have := F.schemes_curves_prop_lem_1552 j hj.le
  have h_step_hyp_6472 := F.supp_iff_lem_64 j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.schemeDef_268 (F.reindex j)) => (S.IsSchemesCurvesLePred14 (F.reindex j)) z) ⁻¹'
        (↑(S.idealDef_184 (F.reindex j)).support : Set ↥(S.artinGaloisDef_40 (F.reindex j)))) := by
    rw [← SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem]
    exact ((S.idealDef_184 (F.reindex j)).comap (S.IsSchemesCurvesLePred14 (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.closed_eq_lem_30 j, S.closed_eq_lem_30 (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', h_mem_hyp_1372⟩
    rw [S'.supp_iff_lem_74] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.schemeDef_268 j) => (F.schemesCurvesDef_54 j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.supp_iff_lem_74]
      refine ⟨SchemesCurvesNs936.schemes_curves_mem_of_scheme_lem_2 _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (h_step_hyp_6472 y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, h_mem_hyp_1372, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.supp_iff_lem_74] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', h_irred_hyp_46, h_mem_hyp_1372, polynomial_rings_eq_lem_148⟩ :=
      (SchemesCurvesNs936.schemes_curves_mem_of_scheme_lem_20 (F.schemesCurvesDef_54 j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, h_mem_hyp_1372⟩
    rw [S'.supp_iff_lem_74]
    refine ⟨h_irred_hyp_46, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (h_step_hyp_6472 y).2 ?_
    have hgy : (F.schemesCurvesDef_54 j hj.le) y ∈ C := by
      rw [← polynomial_rings_eq_lem_148]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem schemes_curves_eq_lem_1146 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    (↑(S'.schemesCurvesDef_344 j) : Set ↥(S'.schemeDef_268 j)) =
      (fun x : ↥(S'.schemeDef_268 j) => (F.schemesCurvesDef_54 j hj.le) x) ⁻¹'
        (↑(S.schemesCurvesDef_344 (F.reindex j)) : Set ↥(S.schemeDef_268 (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_268 j) :=
    S'.schemes_curves_prop_lem_1428 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 (F.reindex j)) :=
    S.schemes_curves_prop_lem_1428 (F.reindex j) (F.schemes_curves_le_lem_102 hj.le)
  rw [S'.schemes_curves_eq_lem_754 j, S.schemes_curves_eq_lem_754 (F.reindex j), F.schemes_curves_eq_lem_1706 j hj]

theorem schemes_curves_eq_lem_3206 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    S'.idealSchemeDef_72 j = (S.idealSchemeDef_72 (F.reindex j)).comap (F.schemesCurvesDef_54 j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_268 j) :=
    S'.schemes_curves_prop_lem_1428 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 (F.reindex j)) :=
    S.schemes_curves_prop_lem_1428 (F.reindex j) (F.schemes_curves_le_lem_102 hj.le)
  have := S'.schemes_curves_prop_lem_492 j hj.le
  have := S.schemes_curves_prop_lem_492 (F.reindex j) (F.schemes_curves_le_lem_102 hj.le)
  have := F.schemes_curves_prop_lem_1552 j hj.le
  have hS : S.IsSuppAbsIffPred2 (F.reindex j) ⊆
      irreducibleComponents ↥(S.schemeDef_268 (F.reindex j)) :=
    fun C hC => ((S.supp_iff_lem_74 (F.reindex j) C).1 hC).1
  have IsConvexMeasureExistsPred82 : (↑(S.schemesCurvesDef_344 (F.reindex j)) : Set ↥(S.schemeDef_268 (F.reindex j)))
      = ⋃₀ S.IsSuppAbsIffPred2 (F.reindex j) := by
    rw [S.schemes_curves_eq_lem_754 (F.reindex j)]
    exact S.closed_eq_lem_30 (F.reindex j)
  have hZ' : (↑(S'.schemesCurvesDef_344 j) : Set ↥(S'.schemeDef_268 j))
      = ⇑(F.schemesCurvesDef_54 j hj.le).base ⁻¹' (⋃₀ S.IsSuppAbsIffPred2 (F.reindex j)) := by
    have h := F.schemes_curves_eq_lem_1146 j hj
    rw [S.schemes_curves_eq_lem_754 (F.reindex j), S.closed_eq_lem_30 (F.reindex j)] at h
    exact h
  rw [S'.ideal_scheme_eq_lem_64 j, S.ideal_scheme_eq_lem_64 (F.reindex j)]
  exact (ideal_scheme_eq_lem_80 (F.schemesCurvesDef_54 j hj.le)
    (S := S.IsSuppAbsIffPred2 (F.reindex j)) (Z := S.schemesCurvesDef_344 (F.reindex j))
    (Z' := S'.schemesCurvesDef_344 j) hS IsConvexMeasureExistsPred82 hZ').symm

theorem schemes_curves_eq_lem_2116 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    ∃ g : S'.schemeDef_120 j ⟶ S.schemeDef_120 (F.reindex j),
      g ≫ S.schemesCurvesDef_642 (F.reindex j) = S'.schemesCurvesDef_642 j ≫ F.schemesCurvesDef_54 j hj.le ∧
        IsPullback g (S'.schemesCurvesDef_642 j) (S.schemesCurvesDef_642 (F.reindex j)) (F.schemesCurvesDef_54 j hj.le) := by
  have key : ∀ J : (S'.schemeDef_268 j).IdealSheafData,
      J = (S.idealSchemeDef_72 (F.reindex j)).comap (F.schemesCurvesDef_54 j hj.le) →
      ∃ g : J.subscheme ⟶ (S.idealSchemeDef_72 (F.reindex j)).subscheme,
        g ≫ (S.idealSchemeDef_72 (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.schemesCurvesDef_54 j hj.le ∧
          IsPullback g J.subschemeι (S.idealSchemeDef_72 (F.reindex j)).subschemeι
            (F.schemesCurvesDef_54 j hj.le) := by
    rintro J rfl
    exact schemes_curves_eq_of_ideal_scheme_lem_222 _ _
  exact key (S'.idealSchemeDef_72 j) (F.schemes_curves_eq_lem_3206 j hj)

def schemesCurvesDef_264 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    S'.schemeDef_120 j ⟶ S.schemeDef_120 (F.reindex j) :=
  (F.schemes_curves_eq_lem_2116 j hj).choose

theorem schemes_curves_eq_lem_3300 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    F.schemesCurvesDef_264 j hj ≫ S.schemesCurvesDef_642 (F.reindex j) =
      S'.schemesCurvesDef_642 j ≫ F.schemesCurvesDef_54 j hj.le :=
  (F.schemes_curves_eq_lem_2116 j hj).choose_spec.1

theorem schemes_curves_eq_of_scheme_lem_1000 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) {Z : Scheme.{u}}
    (h : S.schemeDef_268 (F.reindex j) ⟶ Z) :
    F.schemesCurvesDef_264 j hj ≫ S.schemesCurvesDef_642 (F.reindex j) ≫ h =
      S'.schemesCurvesDef_642 j ≫ F.schemesCurvesDef_54 j hj.le ≫ h := by
  rw [← Category.assoc, F.schemes_curves_eq_lem_3300 j hj, Category.assoc]

theorem schemes_curves_prop_lem_944 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    IsPullback (F.schemesCurvesDef_264 j hj) (S'.schemesCurvesDef_642 j) (S.schemesCurvesDef_642 (F.reindex j))
      (F.schemesCurvesDef_54 j hj.le) :=
  (F.schemes_curves_eq_lem_2116 j hj).choose_spec.2

theorem schemes_curves_eq_lem_560 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    S'.schemesCurvesDef_792 j = (F.schemesCurvesDef_54 j hj.le) ⁻¹ᵁ (S.schemesCurvesDef_792 (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.schemesCurvesDef_792 j) : Set ↥(S'.schemeDef_268 j))
      = (↑(S'.schemesCurvesDef_344 j) : Set ↥(S'.schemeDef_268 j))ᶜ := S'.schemes_curves_eq_lem_2500 j
  have h2 : (↑((F.schemesCurvesDef_54 j hj.le) ⁻¹ᵁ (S.schemesCurvesDef_792 (F.reindex j)))
        : Set ↥(S'.schemeDef_268 j))
      = (fun x : ↥(S'.schemeDef_268 j) => (F.schemesCurvesDef_54 j hj.le) x) ⁻¹'
        (↑(S.schemesCurvesDef_792 (F.reindex j)) : Set ↥(S.schemeDef_268 (F.reindex j))) := rfl
  rw [h1, h2, S.schemes_curves_eq_lem_2500 (F.reindex j), Set.preimage_compl,
    F.schemes_curves_eq_lem_1146 j hj]

theorem schemes_curves_prop_of_scheme_lem_90 (F : SchemesCurvesNs406 S S') (s : ℕ) (hs : s < S.mvpolyPolySuppDef)
    (h_ne_hyp_274 : ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.schemeDef_120 s) (p : P ⟶ S'.schemeDef_56)
    (hcomm : q ≫ S.schemesCurvesDef_642 s ≫ S.IsSchemesCurvesLePred14 s ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 s = p ≫ F.val_fld_4550) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 s) :=
    S.schemes_curves_prop_lem_1428 s hs.le
  constructor
  intro x
  have h_sqrt_hyp_52 : (q ≫ S.schemesCurvesDef_642 s ≫ S.IsSchemesCurvesLePred14 s) ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 s = p ≫ F.val_fld_4550 := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550
  have hcomap := F.prop_fld_894 s hs h_ne_hyp_274
    (pullback (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550)
    (pullback.fst (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550)
    (pullback.snd (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550) hpb
  have hwf : hpb.lift _ _ h_sqrt_hyp_52 ≫ pullback.fst (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550
      = q ≫ S.schemesCurvesDef_642 s ≫ S.IsSchemesCurvesLePred14 s := hpb.lift_fst _ _ h_sqrt_hyp_52
  have matrix_linear_exists_lem_288 : (pullback.fst (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550) ((hpb.lift _ _ h_sqrt_hyp_52) x)
      = (S.IsSchemesCurvesLePred14 s) ((S.schemesCurvesDef_642 s) (q x)) :=
    congrArg (fun f : P ⟶ S.artinGaloisDef_40 s => f x) hwf
  have hfl : (S.schemesCurvesDef_642 s) (q x) ∈ S.schemesCurvesDef_544 s := by
    have h1 : (S.schemesCurvesDef_642 s) (q x) ∈ (↑(S.idealSchemeDef_72 s).support : Set ↥(S.schemeDef_268 s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.ideal_scheme_eq_lem_64 s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.schemesCurvesDef_344 s)).le h1
    rw [S.schemes_curves_eq_lem_754 s] at h2
    exact h2
  have hmem : (S.IsSchemesCurvesLePred14 s) ((S.schemesCurvesDef_642 s) (q x)) ∈
      (↑(S.idealDef_184 s).support : Set ↥(S.artinGaloisDef_40 s)) :=
    S.supp_subset_lem_36 s ⟨_, hfl, rfl⟩
  have h_mem_hyp_668 : (hpb.lift _ _ h_sqrt_hyp_52) x ∈ (↑((S.idealDef_184 s).comap
      (pullback.fst (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550)).support
        : Set ↥(pullback (S.schemesCurvesDef_470.schemesCurvesDef_52 s) F.val_fld_4550)) := by
    rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem, Set.mem_preimage, matrix_linear_exists_lem_288]
    exact hmem
  rw [hcomap] at h_mem_hyp_668
  simp at h_mem_hyp_668

end SchemesCurvesNs406

end SchemesCurvesNs936

end
