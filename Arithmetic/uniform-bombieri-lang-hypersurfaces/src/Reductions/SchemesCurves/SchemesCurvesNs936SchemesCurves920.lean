import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSubsetPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNonempty
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_lem_920 {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have polynomial_rings_eq_lem_148 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr polynomial_rings_eq_lem_148
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have val_fld_128 : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [val_fld_128]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem schemes_curves_mem_lem_64 {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (prop_fld_1338 : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, h_step_hyp_36306, hyU⟩ := schemes_curves_nonempty_lem_6 prop_fld_1338 hC
  have hy : y ∈ closure ({η} : Set X) := by
    have val_fld_128 : closure ({η} : Set X) = C := hη
    rw [val_fld_128]
    exact h_step_hyp_36306
  obtain ⟨z, h_mem_hyp_1992, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ h_mem_hyp_1992

theorem schemes_curves_prop_of_cont_closed_lem_2 {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (polynomial_rings_eq_lem_148 : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have val_fld_128 : closure ({η} : Set X) = C := hη
  have h_mem_hyp_2474 : η ∈ C := by
    rw [← val_fld_128]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact polynomial_rings_eq_lem_148.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, h_mem_hyp_2474, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← val_fld_128]
    exact hcont

theorem schemes_curves_exists_of_closed_lem {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (h_nat_deg_hyp_74 : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have val_fld_128 : closure ({η} : Set X) = C := hη
  have h_mem_hyp_2474 : η ∈ C := by
    rw [← val_fld_128]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [h_nat_deg_hyp_74]
    exact ⟨η, rfl⟩
  obtain ⟨Z, h_ne_hyp_228, IsConvexMeasureExistsPred82⟩ := hmem
  refine ⟨Z, h_ne_hyp_228, ?_⟩
  have h_mem_hyp_1252 : Z ∈ irreducibleComponents W := hF Z h_ne_hyp_228
  have h_step_hyp_25990 : IsClosed Z := isClosed_of_mem_irreducibleComponents Z h_mem_hyp_1252
  have h_subset_hyp_174 : Z ⊆ Set.range f := by
    intro w hw
    rw [← h_nat_deg_hyp_74]
    exact ⟨Z, h_ne_hyp_228, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    irred_prop_of_closed_lem hf h_subset_hyp_174 h_mem_hyp_1252.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← val_fld_128]
    exact (h_step_hyp_25990.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr IsConvexMeasureExistsPred82)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have h_step_hyp_6472 : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset h_subset_hyp_174]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    schemes_curves_prop_of_cont_closed_lem_2 hf.continuous hη (by rw [h_step_hyp_6472]; exact h_step_hyp_25990)
  rwa [h_step_hyp_6472] at hgen

theorem schemes_curves_exists_lem_86 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have val_fld_128 : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have h_mem_hyp_4042 : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have coeff_ne_zero_of_val_lem : (E ∩ Set.range f).Nonempty := ⟨f η, h_mem_hyp_4042, ⟨η, rfl⟩⟩
    have h_subset_hyp_258 : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range coeff_ne_zero_of_val_lem
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have h_mem_hyp_2330 : η ∈ f ⁻¹' E := h_mem_hyp_4042
    have h_irred_hyp_50 : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure h_mem_hyp_2330⟩, hpre.closure⟩
    have h_subset_hyp_152 : C ⊆ closure (f ⁻¹' E) := by
      rw [← val_fld_128]
      exact closure_mono (Set.singleton_subset_iff.mpr h_mem_hyp_2330)
    have h_step_hyp_16948 : closure (f ⁻¹' E) ⊆ C := hC.2 h_irred_hyp_50 h_subset_hyp_152
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨h_val_hyp_36, x, rfl⟩
      exact ⟨x, h_step_hyp_16948 (subset_closure h_val_hyp_36), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← val_fld_128]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := h_subset_hyp_258
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem schemes_curves_prop_of_scheme_lem_250 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.IsOpenImmersion S.schemesCurvesDef_364 := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) :=
    (Limits.coprod.rightUnitor (S.schemeDef_268 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.schemesCurvesDef_364 := by
    rw [SchemesCurvesNs374.schemes_curves_eq_lem_3136]
    infer_instance
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_362 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (n : ℕ) :
    n ≤ S.mvpolyPolySuppDef → ∀ (C : Set ↥(S.schemeDef_268 n)),
      C ∈ irreducibleComponents ↥(S.schemeDef_268 n) → ∀ η : ↥(S.schemeDef_268 n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.schemeDef_268 0),
        IsGenericPoint ((S.schemesCurvesDef_328 n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.mvpolyPolySuppDef := hn
    obtain ⟨C', hC', h_step_hyp_46490, -⟩ :=
      SchemesCurvesNs560.schemes_curves_mem_lem_230 S.schemesCurvesDef_384 (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, h_step_hyp_37530⟩ := ih (le_of_lt hm) C' hC' ((S.schemesCurvesDef_570 m).base η) h_step_hyp_46490
    exact ⟨D, hD, h_step_hyp_37530⟩

theorem schemes_curves_prop_lem_600 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred66 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := schemes_curves_prop_of_scheme_lem_724 polynomial_rings_eq_lem_6492
  apply schemes_curves_prop_lem_920
  intro C hC η hη
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_41940⟩ :=
    schemes_curves_exists_of_closed_lem
      (closed_prop_of_scheme_lem_4 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i)
      (schemes_curves_subset_of_scheme_lem_2 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i)
      (schemes_curves_prop_of_scheme_lem_212 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i hi).symm hC hη
  have hZc := schemes_curves_subset_of_scheme_lem_2 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i IsConvexMeasureExistsPred82
  obtain ⟨D, hD, h_step_hyp_37530⟩ :=
    schemes_curves_prop_of_scheme_lem_362 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)
      (fun j hj =>
        schemes_curves_prop_of_scheme_lem_296 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) j hj)
      i (le_of_lt hi) Z hZc _ h_step_hyp_41940
  have := schemes_curves_prop_of_scheme_lem_250 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)
  obtain ⟨E, hE, h_step_hyp_31268⟩ :=
    schemes_curves_exists_lem_86
      (Scheme.Hom.isOpenEmbedding
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_364)
      hD h_step_hyp_37530
  have h_cont_eq_hyp : Dense ((polynomial_rings_eq_lem_6492.smoothLocus : Set ↥Y)) := polynomial_rings_eq_lem_6492.dense_smoothLocus_of_perfectField
  have hmem := schemes_curves_mem_lem_64
    (U := (polynomial_rings_eq_lem_6492.smoothLocus : Set ↥Y)) (polynomial_rings_eq_lem_6492.smoothLocus).isOpen h_cont_eq_hyp hE h_step_hyp_31268
  rw [Set.mem_preimage, SchemesCurvesNs374.schemes_curves_eq_lem_3936]
  exact hmem

end SchemesCurvesNs936

end
