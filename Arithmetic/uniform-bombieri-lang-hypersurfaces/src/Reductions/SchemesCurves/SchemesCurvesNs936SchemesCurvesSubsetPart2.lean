import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart61
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme38
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNonempty
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_subset_of_closed_irred_lem_2 {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem schemes_curves_exists_of_closed_irred_lem_2 {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (polynomial_rings_eq_lem_148 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert polynomial_rings_eq_lem_148 hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ h_step_hyp_7400
    obtain ⟨x, hx⟩ := hs.1
    have hx' := h_step_hyp_7400 hx
    simp at hx'
  · intro a G _ ih h_step_hyp_48136 h_step_hyp_7400
    have h_closed_hyp_68 : IsClosed a := h_step_hyp_48136 a (Finset.mem_insert_self a G)
    have h_closed_mem_hyp_2 : ∀ Z ∈ G, IsClosed Z := fun Z IsConvexMeasureExistsPred82 => h_step_hyp_48136 Z (Finset.mem_insert_of_mem IsConvexMeasureExistsPred82)
    have h_step_hyp_53996 : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z IsConvexMeasureExistsPred82 => h_closed_mem_hyp_2 Z IsConvexMeasureExistsPred82)
    have h_step_hyp_51202 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := h_step_hyp_7400 hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases schemes_curves_subset_of_closed_irred_lem_2 hs h_closed_hyp_68 h_step_hyp_53996 h_step_hyp_51202 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_12500⟩ := ih h_closed_mem_hyp_2 hh
      exact ⟨Z, Finset.mem_insert_of_mem IsConvexMeasureExistsPred82, h_le_hyp_12500⟩

theorem schemes_curves_exists_of_closed_irred_lem {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (polynomial_rings_eq_lem_148 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_ne_zero_hyp_1822⟩ :=
    schemes_curves_exists_of_closed_irred_lem_2 hs hF.toFinset
      (fun Z IsConvexMeasureExistsPred82 => polynomial_rings_eq_lem_148 Z (hF.mem_toFinset.mp IsConvexMeasureExistsPred82))
      (by
        intro y hy
        obtain ⟨Z, h_ne_hyp_228, h_step_hyp_43908⟩ := hsub hy
        refine ⟨Z, ?_, h_step_hyp_43908⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using h_ne_hyp_228)
  exact ⟨Z, hF.mem_toFinset.mp IsConvexMeasureExistsPred82, h_ne_zero_hyp_1822⟩

private theorem schemes_curves_eq_of_closed_lem_10 {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem schemes_curves_prop_of_closed_lem_4 {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (h_step_hyp_5486 : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu core_arithmetic_eq_lem_15176 artin_galois_eq_lem_9628 artin_galois_eq_lem_4258
  obtain ⟨U, hU, h_eq_hyp_3798⟩ := schemes_curves_eq_of_closed_lem_10 hf hu
  obtain ⟨V, hV, h_step_hyp_53082⟩ := schemes_curves_eq_of_closed_lem_10 hf core_arithmetic_eq_lem_15176
  obtain ⟨x, hxt, hxu⟩ := artin_galois_eq_lem_9628
  obtain ⟨y, polynomial_rings_le_lem_1006, hyv⟩ := artin_galois_eq_lem_4258
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [h_eq_hyp_3798]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [h_step_hyp_53082]; exact hyv
    exact hy'
  obtain ⟨z, hzt, h_mem_hyp_1992, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, polynomial_rings_le_lem_1006, hyV⟩
  obtain ⟨w, rfl⟩ := h_step_hyp_5486 hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := h_mem_hyp_1992
    rw [h_eq_hyp_3798] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [h_step_hyp_53082] at hw
    exact hw

theorem irred_prop_of_closed_lem {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (h_step_hyp_5486 : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, schemes_curves_prop_of_closed_lem_4 hf h_step_hyp_5486 ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := h_step_hyp_5486 hz
  exact ⟨w, hz⟩

theorem schemes_curves_subset_of_scheme_lem_2 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppAbsIffPred2 i ⊆
      irreducibleComponents ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268 i) := by
  intro C hC
  exact (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).supp_iff_lem_74 i C).mp hC).1

theorem closed_prop_of_scheme_lem_4 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_72 i).subschemeι

theorem schemes_curves_prop_of_scheme_lem_212 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef) :
    Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base =
      ⋃₀ ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppAbsIffPred2 i) := by
  have h_step_hyp_52980 : TopologicalSpace.NoetherianSpace
      ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268 i) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_696 ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A)
      (SchemesCurvesNs368.schemes_curves_le_lem_346 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base =
      (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_72 i).support :
        Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_72 i)
  rw [h1, SchemesCurvesNs374.ideal_scheme_eq_lem_64, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    SchemesCurvesNs374.schemes_curves_eq_lem_754, SchemesCurvesNs374.closed_eq_lem_30]

theorem schemes_curves_prop_lem_1672 (A : IdealSchemeStruct58.{u}) (hA : SchemesCurvesNs956 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred52 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  show (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_222
      (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef = ⊤
  have htop : (SchemesCurvesNs368.schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A).ideal
      ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A).mvpolyPolySuppDef = ⊤ := by
    have h := hA.val_fld_4564 k (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_56
      (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_48
      (AlgebraicGeometry.Scheme.Hom.ker (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).emb)
      (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).val_fld_4150
      ([] : List (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_56.IdealSheafData)
      (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).val_fld_760
    rw [SchemesCurvesNs226.schemes_curves_eq_lem_1822] at h
    exact h
  have hno : ∀ C : Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef),
      C ∉ irreducibleComponents ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have h_closed_hyp_34 : IsClosed (⇑(((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A).IsSchemesCurvesLePred14
        ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A).mvpolyPolySuppDef).base '' C) :=
      (SchemesCurvesNs560.closed_prop_lem_32
        ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, h_step_hyp_30152⟩ := SchemesCurvesNs368.schemes_curves_prop_lem_864 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A
      ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A).mvpolyPolySuppDef le_rfl C hC ξ hξ h_closed_hyp_34
    rw [htop] at h_step_hyp_30152
    have matrix_linear_le_lem_662 : (0 : ℕ∞) = 1 := (ideal_eq_zero_lem_46 _).symm.trans h_step_hyp_30152
    simp at matrix_linear_le_lem_662
  have : IsEmpty ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268
      (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_222
      (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef).support :
      Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).mpr hsupp

theorem schemes_curves_prop_lem_352 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred4 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ i hi j hj C hC h_subset_hyp_102
  have hle : i ≤ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef := le_of_lt hi
  have h_step_hyp_52980 : TopologicalSpace.NoetherianSpace
      ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268 i) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_696 ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A)
      (SchemesCurvesNs368.schemes_curves_le_lem_346 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base :=
    closed_prop_of_scheme_lem_4 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i
  have hrange : Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base =
      ⋃₀ ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppAbsIffPred2 i) :=
    schemes_curves_prop_of_scheme_lem_212 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i hi
  have h_subset_hyp_40 : (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppAbsIffPred2 i ⊆
      irreducibleComponents ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268 i) :=
    schemes_curves_subset_of_scheme_lem_2 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i
  have hfin : ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppAbsIffPred2 i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset h_subset_hyp_40
  have h_step_hyp_45642 : IsIrreducible C := hC.1
  have h_irred_hyp_92 :
      IsIrreducible (⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base '' C) :=
    h_step_hyp_45642.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, h_step_hyp_17582, h_step_hyp_13964⟩ :=
    schemes_curves_exists_of_closed_irred_lem h_irred_hyp_92 hfin
      (fun Z IsConvexMeasureExistsPred82 => isClosed_of_mem_irreducibleComponents _ (h_subset_hyp_40 IsConvexMeasureExistsPred82))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have h_mem_hyp_186 : C₀ ∈ irreducibleComponents
      ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemeDef_268 i) := h_subset_hyp_40 h_step_hyp_17582
  have h_subset_hyp_230 :
      C₀ ⊆ Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem h_step_hyp_17582
  have hpre : IsIrreducible
      (⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base ⁻¹' C₀) :=
    irred_prop_of_closed_lem hfemb h_subset_hyp_230 h_mem_hyp_186.1
  have h_subset_hyp_152 : C ⊆ ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base ⁻¹' C₀ :=
    fun z hz => h_step_hyp_13964 ⟨z, hz, rfl⟩
  have h_step_hyp_50554 : ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre h_subset_hyp_152
  have h_step_hyp_6472 : ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base '' C = C₀ := by
    refine Set.Subset.antisymm h_step_hyp_13964 ?_
    intro z hz
    obtain ⟨w, rfl⟩ := h_subset_hyp_230 hz
    exact ⟨w, h_step_hyp_50554 hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober h_mem_hyp_186.1 (isClosed_of_mem_irreducibleComponents _ h_mem_hyp_186)
  have h_mem_hyp_1266 : ξ ∈ ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base '' C := by
    rw [h_step_hyp_6472]
    exact hξ.mem
  obtain ⟨w, h_step_hyp_59352, hw⟩ := h_mem_hyp_1266
  have hmem : ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base ξ ∈
      ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i ≫
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base '' C := by
    refine ⟨w, h_step_hyp_59352, ?_⟩
    show ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base
        (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base w) =
      ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base ξ
    rw [hw]
  have hx := h_subset_hyp_102 hmem
  have h_step_hyp_50840 := SchemesCurvesNs560.schemes_curves_prop_lem_366
    ((schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 A)
    (SchemesCurvesNs368.schemes_curves_le_lem_346 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A) i hle
    C₀ h_mem_hyp_186 ξ hξ
  exact SchemesCurvesNs368.schemes_curves_not_of_ideal_supp_lem_2 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A i hle
    (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).boundary_2 i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx h_step_hyp_50840

end SchemesCurvesNs936

end
