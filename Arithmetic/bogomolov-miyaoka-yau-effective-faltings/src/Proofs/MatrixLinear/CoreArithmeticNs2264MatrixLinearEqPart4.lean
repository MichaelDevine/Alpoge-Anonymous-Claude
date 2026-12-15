import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem matrix_linear_eq_lem_5574 : IsMatrixLinearEqPred1632 := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have combinatoricsGraphDef_88 : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have tensorPower : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v core_arithmetic_eq_lem_15176 => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v core_arithmetic_eq_lem_15176, ih _ (h.map v core_arithmetic_eq_lem_15176)]
  have r1 : MatrixLinearCommNs e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v core_arithmetic_eq_lem_15176 => ⟨h.map v core_arithmetic_eq_lem_15176.1,
    (hf v core_arithmetic_eq_lem_15176.1).trans ((congrArg T' core_arithmetic_eq_lem_15176.2).trans (map_zero _))⟩, fun v core_arithmetic_eq_lem_15176 => h.pow v core_arithmetic_eq_lem_15176.1⟩
  have r2 : MatrixLinearCommNs e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩; exact ⟨_, h.map v core_arithmetic_eq_lem_15176, hf v core_arithmetic_eq_lem_15176⟩, by rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩; rw [tensorPower e v core_arithmetic_eq_lem_15176, h.pow v core_arithmetic_eq_lem_15176]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := sumDef_10 ζ T W)
    (g := fun j => sumDef_10 ζ T (W ⊓ LinearMap.ker f) j + sumDef_10 ζ T' (W.map f) j) fun j _ => by
      rw [sumDef_10, combinatoricsGraphDef_88 _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨⟨v, core_arithmetic_eq_lem_15176.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v core_arithmetic_eq_lem_15176.1, End.mem_eigenspace_iff.1 core_arithmetic_eq_lem_15176.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, combinatoricsGraphDef_88 W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold sumDef_10 at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
