import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart2
import Proofs.CoreArithmetic.WittSubspaceNs904CoreArithmetic2590

namespace SmoothHypersurfaces

open Arithmetic2 Arithmetic2.Hyperbolic

theorem core_arithmetic_eq_lem_19960 : ExplicitBounds :=
  have i := Log2.core_arithmetic_eq_lem_13418
  have s := Log2.core_arithmetic_prop_lem_2590
  have t := WittSubspaceNs904.core_arithmetic_prop_lem_2590
  ⟨t.compactness, t.val_fld_5374 t.val_fld_2738 t.val_fld_2080, t.evaluation, WittSubspaceNs904.core_arithmetic_eq_lem_18594,
    s.val_fld_3556 i.resolution i.principal i.val_fld_2572 (s.val_fld_3744 i.val_fld_1758), i.IsMvpolyPolyAbsEventuallyPred,
    i.val_fld_860, i.val_fld_6496, i.val_fld_4980, i.val_fld_3118, i.val_fld_3974, i.val_fld_390,
    i.val_fld_5198, i.val_fld_5348, i.polynomial_rings_eq_lem_3246, WittSubspaceNs904.core_arithmetic_eq_lem_8054⟩

end SmoothHypersurfaces
