import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

universe u

variable {R : Type u} [CommRing R]

private theorem schemes_curves_eq_of_ideal_lem_88 (I : Ideal R) (x : ↥(polySubmoduleIdealDef I 0)) :
    algebraMap ↥(polySubmoduleIdealDef I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem schemes_curves_eq_of_ideal_lem_540 (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(polySubmoduleIdealDef I 0) ↥(reesAlgebra I) (idealBijIdealDef I r) := by
  apply Subtype.ext
  rw [schemes_curves_eq_of_ideal_lem_88, poly_eq_of_ideal_lem_10]
  rfl

private noncomputable def idealDef_132 (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(polySubmoduleIdealDef I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [schemes_curves_eq_of_ideal_lem_540]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(polySubmoduleIdealDef I 0) s) _

private theorem schemes_curves_mem_of_ideal_lem (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ idealDef_132 I s) :
    x ∈ Algebra.adjoin ↥(polySubmoduleIdealDef I 0) s := hx

private theorem schemes_curves_mem_of_ideal_lem_42 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(polySubmoduleIdealDef I 0) s) :
    x ∈ idealDef_132 I s := hx

private theorem schemes_curves_le_of_ideal_lem_44 (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ idealDef_132 I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact schemes_curves_mem_of_ideal_lem_42 I s y (Algebra.subset_adjoin hy)

private theorem schemes_curves_eq_of_ideal_lem_236 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(polySubmoduleIdealDef I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact schemes_curves_mem_of_ideal_lem I s x (schemes_curves_le_of_ideal_lem_44 I s hx)

theorem IdealStruct88 (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(polySubmoduleIdealDef I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, schemes_curves_eq_of_ideal_lem_236 I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance h_step_hyp_6426 (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(polySubmoduleIdealDef I 0) ↥(reesAlgebra I) :=
  IdealStruct88 I

private theorem schemes_curves_prop_of_scheme_lem_174 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem schemes_curves_prop_of_ideal_lem_40 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (SchemesCurvesNs310.idealDef_60 I) := by
  have hft : Algebra.FiniteType ↥(polySubmoduleIdealDef I 0) ↥(reesAlgebra I) :=
    IdealStruct88 I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (polySubmoduleIdealDef I)) :=
    inferInstance
  rw [SchemesCurvesNs310.schemes_curves_eq_of_ideal_lem_196]
  exact schemes_curves_prop_of_scheme_lem_174 _ _ h1 (isIso_SpecMap_iff.mpr (idealBijIdealDef I).bijective)

instance h_step_hyp_26894 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (SchemesCurvesNs310.idealDef_60 I) :=
  schemes_curves_prop_of_ideal_lem_40 I

theorem schemes_curves_finite_of_ideal_lem_2 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesNs310.idealDef_60 I) := by
  have := schemes_curves_prop_of_ideal_lem_40 I
  infer_instance

instance h_step_hyp_45942 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesNs310.idealDef_60 I) :=
  schemes_curves_finite_of_ideal_lem_2 I

theorem schemes_curves_prop_of_ideal_lem_94 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (SchemesCurvesNs310.idealDef_60 I) := by
  have := schemes_curves_prop_of_ideal_lem_40 I
  infer_instance

instance h_step_hyp_63026 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (SchemesCurvesNs310.idealDef_60 I) :=
  schemes_curves_prop_of_ideal_lem_94 I

theorem schemes_curves_prop_of_ideal_lem_164 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (SchemesCurvesNs310.idealDef_60 I) := by
  have := schemes_curves_prop_of_ideal_lem_40 I
  infer_instance

instance h_step_hyp_24222 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (SchemesCurvesNs310.idealDef_60 I) :=
  schemes_curves_prop_of_ideal_lem_164 I

end SchemesCurvesNs936
