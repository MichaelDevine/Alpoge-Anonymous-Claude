import Mathlib
import Reductions.Scheme.SchemeSheafIdeal8
import Reductions.Scheme.SchemeMod20

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def AuxNs491 (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : AuxStruct71 X) : Prop :=
  AlgebraicGeometry.Smooth (s.auxDef_109 ≫ f) ∧
  AlgebraicGeometry.IsProper s.auxDef_109 ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.auxDef_109 f.smoothLocus) ∧
  Dense (s.auxDef_109.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.auxDef_8758 ((aux_sym_6247 f : TopologicalSpace.Closeds X) : Set X) ∧
  AuxNs4531 (schemeSheafDef_13 s.auxDef_109 (aux_sym_6247 f))

theorem scheme_iff_lem_5 (R : schemeDef_214.{u}) :
    schemeDef_160 R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        AuxNs491 k X f (R k X f) :=
  Iff.rfl

end AuxNs6572

end
