import Mathlib
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def AuxNs2902 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
    (q : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c))),
    AlgebraicGeometry.Smooth q ∧
      q ≫ schemeDef_189 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
      schemeSheafComapDef_13 t.ker U = (schemeSheafIdealDef k c Finset.univ).comap q

theorem finset_comap_iff_of_scheme_lem {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) :
    AuxNs2902 s t c ↔
      ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
        (q : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c))),
        AlgebraicGeometry.Smooth q ∧
          q ≫ schemeDef_189 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
          schemeSheafComapDef_13 t.ker U = (schemeSheafIdealDef k c Finset.univ).comap q :=
  Iff.rfl

end AuxNs6572

end
