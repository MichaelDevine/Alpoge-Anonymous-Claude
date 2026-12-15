module
public import Proofs.AbelianHeights.CorollariesAbelianHeights592

@[expose] public section

namespace Corollaries

open MvPolynomial CombinatoricsGraphPointsNs

theorem abs_eq_lem_1292 : MatrixLinearStruct242 := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [mvpolyPolyMvpolyDef_16]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.mvpolyPolyMvpolyDef_16 i) (f.form e)).symm

end Corollaries
