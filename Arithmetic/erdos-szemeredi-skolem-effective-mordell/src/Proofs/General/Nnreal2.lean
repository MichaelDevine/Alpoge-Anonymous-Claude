import Proofs.MvPolynomial.MvpolyPrimeLogLe

open scoped NNReal
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_5167.aux_sym_10514

theorem aux_lem_2356 : auxDef_1757 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ aux_sym_5464 k := by
    unfold aux_sym_5464
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, nnrealDef_175 x m ≤ 1 := fun m => by
    unfold nnrealDef_175
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show auxDef_709 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end aux_sym_5167.E.AuxNs5223
