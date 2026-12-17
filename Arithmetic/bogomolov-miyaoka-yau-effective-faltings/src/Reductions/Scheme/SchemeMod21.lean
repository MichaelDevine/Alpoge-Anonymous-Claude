import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem scheme_lem_61 (R : AuxNs2866.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : AuxStruct71 Y),
      schemeDef_54 R k Y p B → schemeDef_54 R k Y p B' → B.AuxNs202 B' := by
  intro k hk aux_sym_6142 Y p hft hqc h_step_23599 B B' hB hB'
  obtain ⟨W, q, g, h_step_43811, h_step_21885, h_step_33908, h_step_34479, h_step_31211, h_step_49854, hcomp⟩ :=
    scheme_eq_lem_60 Y p
  have : AlgebraicGeometry.IsAffine W := h_step_43811
  have : AlgebraicGeometry.IsReduced W := h_step_21885
  have : AlgebraicGeometry.LocallyOfFiniteType q := h_step_33908
  have : AlgebraicGeometry.QuasiCompact q := h_step_34479
  have : AlgebraicGeometry.Etale g := h_step_31211
  have : AlgebraicGeometry.Surjective g := h_step_49854
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => h_step_49854.surj y
  exact (hB W q g hcomp hs).aux_sym_188 (hB' W q g hcomp hs) (AuxStruct71.of_scheme_lem_83 _)

end AuxNs6572

end
