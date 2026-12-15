module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part3
public import Proofs.CoreArithmetic.ModularFormProd140

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma discr_exists_lem_8 : MDiff discrMatrixDef :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem core_arithmetic_eq_lem_18926 :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ PolynomialRingsNs2194 1 1 discrMatrixDef (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.has_sum_prop_lem
  refine ⟨c, hc0, discr_exists_lem_8, fun τ => ?_⟩
  simpa [discrMatrixDef, ModularForm.discrDef_10] using hc τ

end Corollaries
