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

def schemeDef_270 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    ((pullback s.schemesCurvesDef_12 (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.schemesCurvesDef_12 (d.cover.f i)).trans (d.schemeDef i).symm

theorem schemes_curves_eq_lem_1046 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    (d.schemeDef_270 i).hom ≫ (d.seq i).schemesCurvesDef_12 = pullback.snd s.schemesCurvesDef_12 (d.cover.f i) := by
  rw [schemeDef_270]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.schemes_curves_eq_lem_996 i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem schemes_curves_eq_lem_1274 (d : SchemesCurvesNs564 k f s) : IsProper s.schemesCurvesDef_12 := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).schemesCurvesDef_12 := by
    intro i
    obtain ⟨-, h, -⟩ := d.prop_fld_546 i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.schemes_curves_eq_lem_1046 i]
  have := key i
  infer_instance

end SchemesCurvesNs564

end SchemesCurvesNs936

end
