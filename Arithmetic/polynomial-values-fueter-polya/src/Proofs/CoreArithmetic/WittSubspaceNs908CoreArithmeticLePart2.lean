import Proofs.PolynomialRings.WittSubspaceNs908AbsMvpolyPoly

open scoped NNReal
namespace Arithmetic2.E.WittSubspaceNs908
open Arithmetic2.ConstantTuple

theorem core_arithmetic_le_lem_530 : PolynomialRingsStruct70 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ constantSizeC k := by
    unfold constantSizeC
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, absDef_454 x m ≤ 1 := fun m => by
    unfold absDef_454
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show absDef_50 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end Arithmetic2.E.WittSubspaceNs908
