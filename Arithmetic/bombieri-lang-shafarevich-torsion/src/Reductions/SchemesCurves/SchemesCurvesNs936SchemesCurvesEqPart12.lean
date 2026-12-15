import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeLeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_eq_of_ideal_scheme_lem_48 {X Y : Scheme.{u}} (p : Y ⟶ X)
    (B : List X.IdealSheafData) (E' : List Y.IdealSheafData) (j : ℕ)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap p) B) E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (List.map (fun D => D.comap p) B))
    (hj : j < B.length) (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs932.SchemesCurvesNs256 (List.take (E'.length - 1) (E'.eraseIdx j))
      (List.map (fun D => D.comap p) (List.take (B.length - 1) (B.eraseIdx j))) := by
  have e1 : List.take (E'.length - 1) (E'.eraseIdx j) = E'.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt h_le_hyp_9772))
  have e2 : List.take (B.length - 1) (B.eraseIdx j) = B.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))
  rw [e1, e2, ← List.eraseIdx_map]
  exact h_step_hyp_35208.symm.schemes_curves_prop_of_ideal_scheme_lem_2 j h_step_hyp_61534

private theorem closed_abs_subset_lem_2 {X : Type u} [TopologicalSpace X]
    (complex_analytic_eq_lem_858 : ∀ x : X, IsOpen (connectedComponent x)) (P : Set X) :
    IsClosed {x : X | connectedComponent x ⊆ P} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, complex_analytic_eq_lem_858 x, mem_connectedComponent⟩
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  intro hsub
  refine hx ?_
  rw [connectedComponent_eq hy]
  exact hsub

theorem schemes_curves_prop_of_ideal_lem_324 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (E'.length - 1)
        ((idealDef_74 ((T.injDef K f).idealDef_138 E')).eraseIdx j))
      (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
        (List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j))) := by
  rw [ideal_lt_lem_2 ((T.injDef K f).idealDef_138 E'), ideal_lt_lem_2 T]
  exact schemes_curves_eq_of_ideal_scheme_lem_48 (schemesCurvesDef_180 T K f) T.boundary E' j h_step_hyp_35208 h_step_hyp_61534 hj h_le_hyp_9772

theorem schemes_curves_prop_lem_1302 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) : IsSuppSchemeLtPred2 T j hj := by
  intro h
  have := hV.schemes_curves_eq_lem_40
  have := SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_70 (T.boundary.get ⟨j, hj⟩)
  have h_step_hyp_4624 : TopologicalSpace.NoetherianSpace
      ↥((schemesCurvesDef_664 T j hj h).toScheme) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(schemesCurvesDef_770 T j hj))
  have hqc : AlgebraicGeometry.QuasiCompact
      ((schemesCurvesDef_664 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) := by
    constructor
    intro V _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  have hclosed : IsClosed (schemesCurvesDef_770 T j hj) :=
    closed_abs_subset_lem_2
      (fun x => schemes_curves_prop_lem_1180 _ x) _
  have hinj : Function.Injective ⇑(T.boundary.get ⟨j, hj⟩).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).injective
  have h_step_hyp_6472 : IsClosed (⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' schemesCurvesDef_770 T j hj) :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).isClosedMap _ hclosed
  have hU : Set.range ⇑(schemesCurvesDef_664 T j hj h).ι = schemesCurvesDef_770 T j hj :=
    Scheme.Opens.range_ι _
  have hcomp : ⇑((schemesCurvesDef_664 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
      = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ∘ ⇑(schemesCurvesDef_664 T j hj h).ι := by
    funext x
    simp
  have hrange :
      Set.range ⇑((schemesCurvesDef_664 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
        = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' schemesCurvesDef_770 T j hj := by
    rw [hcomp, Set.range_comp, hU]
  have hsupp : ((AlgebraicGeometry.Scheme.Hom.ker
        ((schemesCurvesDef_664 T j hj h).ι ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme)
      = closure (Set.range
          ⇑((schemesCurvesDef_664 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [hsupp, hrange, h_step_hyp_6472.closure_eq]
  exact Set.preimage_image_eq _ hinj

end SchemesCurvesNs70

end SchemesCurvesNs936
