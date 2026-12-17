import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Polynomial.PolySubmoduleLinearMapMem

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

universe u

variable {R : Type u} [CommRing R]

private theorem alg_hom_eq_of_ideal_lem_4 (I : Ideal R) (x : ↥(polySubmoduleLinearMapDef I 0)) :
    algebraMap ↥(polySubmoduleLinearMapDef I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem alg_hom_of_ideal_lem_8 (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(polySubmoduleLinearMapDef I 0) ↥(reesAlgebra I) (idealRingHomDef_13 I r) := by
  apply Subtype.ext
  rw [alg_hom_eq_of_ideal_lem_4, poly_eq_of_ideal_lem_5]
  rfl

private noncomputable def idealSubalgebraDef_6 (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(polySubmoduleLinearMapDef I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [alg_hom_of_ideal_lem_8]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(polySubmoduleLinearMapDef I 0) s) _

private theorem mem_of_ideal_lem_2 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ idealSubalgebraDef_6 I s) :
    x ∈ Algebra.adjoin ↥(polySubmoduleLinearMapDef I 0) s := hx

private theorem mem_of_ideal_lem_27 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(polySubmoduleLinearMapDef I 0) s) :
    x ∈ idealSubalgebraDef_6 I s := hx

private theorem le_of_ideal_lem_38 (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ idealSubalgebraDef_6 I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact mem_of_ideal_lem_27 I s y (Algebra.subset_adjoin hy)

private theorem eq_of_ideal_lem_48 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(polySubmoduleLinearMapDef I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact mem_of_ideal_lem_2 I s x (le_of_ideal_lem_38 I s hx)

theorem of_ideal_lem_111 (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(polySubmoduleLinearMapDef I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, eq_of_ideal_lem_48 I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance h_step_5620 (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(polySubmoduleLinearMapDef I 0) ↥(reesAlgebra I) :=
  of_ideal_lem_111 I

private theorem of_scheme_lem_107 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem of_ideal_lem_15 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (SchemePolyNs.schemeIdealRingHomDef I) := by
  have hft : Algebra.FiniteType ↥(polySubmoduleLinearMapDef I 0) ↥(reesAlgebra I) :=
    of_ideal_lem_111 I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (polySubmoduleLinearMapDef I)) :=
    inferInstance
  rw [SchemePolyNs.scheme_ring_hom_of_ideal_lem]
  exact of_scheme_lem_107 _ _ h1 (isIso_SpecMap_iff.mpr (idealRingHomDef_13 I).bijective)

instance h_step_23780 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (SchemePolyNs.schemeIdealRingHomDef I) :=
  of_ideal_lem_15 I

theorem of_ideal_lem_7 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (SchemePolyNs.schemeIdealRingHomDef I) := by
  have := of_ideal_lem_15 I
  infer_instance

instance h_step_40560 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (SchemePolyNs.schemeIdealRingHomDef I) :=
  of_ideal_lem_7 I

theorem of_ideal_lem_38 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (SchemePolyNs.schemeIdealRingHomDef I) := by
  have := of_ideal_lem_15 I
  infer_instance

instance h_step_55800 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (SchemePolyNs.schemeIdealRingHomDef I) :=
  of_ideal_lem_38 I

theorem of_ideal_lem_57 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (SchemePolyNs.schemeIdealRingHomDef I) := by
  have := of_ideal_lem_15 I
  infer_instance

instance h_step_21456 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (SchemePolyNs.schemeIdealRingHomDef I) :=
  of_ideal_lem_57 I

end AuxNs6572
