import Proofs.MvPolynomial.MvpolyPrimeLog10

open scoped NNReal
namespace aux_sym_4781.AuxNs6241

variable [AuxNs32]

theorem aux_lem_3417 : auxDef_6141 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ AuxNs32.sz k := by have := AuxNs32.aux_sym_7269 k; omega
  have hM : ∀ m : ι, nnrealDef_118 x m ≤ 1 := fun m => by
    unfold nnrealDef_118
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show aux_sym_7156 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end aux_sym_4781.AuxNs6241
