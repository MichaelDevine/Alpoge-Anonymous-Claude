import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart30
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs564

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SchemesCurvesNs174 X}

theorem schemes_curves_prop_lem_840 (d : SchemesCurvesNs564 k f s) :
    Dense ((s.schemesCurvesDef_12 ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV h_nonempty_hyp_18
  obtain ⟨x, hxV⟩ := h_nonempty_hyp_18
  obtain ⟨i, y, hy⟩ := d.schemes_curves_exists_lem_124 x
  have hres := (d.prop_fld_546 i).2.2.2.1
  have hW : IsOpen (((d.schemesCurvesDef_186 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.schemesCurvesDef_186 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have h_step_hyp_4652 : y ∈ (((d.schemesCurvesDef_186 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.schemesCurvesDef_186 i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, h_step_hyp_4652⟩
  refine ⟨(d.schemesCurvesDef_186 i).base z, matrix_linear_eq_lem_13028, ?_⟩
  have hmem : ((d.seq i).schemesCurvesDef_12).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.schemes_curves_eq_lem_1162 i]
    exact hz2
  have hbase : (s.schemesCurvesDef_12).base ((d.schemesCurvesDef_186 i).base z)
      = (d.cover.f i).base (((d.seq i).schemesCurvesDef_12).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.schemes_curves_eq_lem_678 i)
    simpa using h
  show (s.schemesCurvesDef_12).base ((d.schemesCurvesDef_186 i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end SchemesCurvesNs564

end SchemesCurvesNs936

end
