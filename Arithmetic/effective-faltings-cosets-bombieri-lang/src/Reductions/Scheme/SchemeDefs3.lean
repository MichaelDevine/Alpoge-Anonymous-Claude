import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafList16

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs3935 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AuxNs5119 k Y p) where
  fld_1943 : ℕ
  dim : ℕ
  toAffine : G.aux_sym_2645 ⟶ schemeDef_223 k (ULift.{u} (Fin dim))
  fld_950 : 1 ≤ fld_1943
  aux_sym_10455 : 1 ≤ dim
  fld_1458 : AlgebraicGeometry.IsClosedImmersion toAffine
  fld_2025 : toAffine ≫ schemeDef_189 k (ULift.{u} (Fin dim)) = G.aux_sym_4708
  h_step_14464 :
    AuxNs2902 (schemeDef_189 k (ULift.{u} (Fin dim))) toAffine fld_1943

namespace AuxNs3935

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : AuxNs5119 k Y p}

instance h_step_43496 (P : AuxNs3935 G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.fld_1458

end AuxNs3935

def AuxNs6100.schemeDef_288 (R : AuxNs6100.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : AuxNs5119 k Y p),
    AuxNs3935 D → AuxNs3935 D' →
    (R k Y p D).AuxNs202 (R k Y p D')

end AuxNs6572

end
