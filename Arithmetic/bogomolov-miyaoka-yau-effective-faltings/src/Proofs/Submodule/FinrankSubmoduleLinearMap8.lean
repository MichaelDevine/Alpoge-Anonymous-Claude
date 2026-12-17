import Proofs.Derivation.DerivationMatrixDet29

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_13247 : auxDef_11707 := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have aux_sym_1009 : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have aux_sym_9569 : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v aux_sym_6589 => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v aux_sym_6589, ih _ (h.map v aux_sym_6589)]
  have r1 : AuxNs5071 e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v aux_sym_6589 => ⟨h.map v aux_sym_6589.1,
    (hf v aux_sym_6589.1).trans ((congrArg T' aux_sym_6589.2).trans (map_zero _))⟩, fun v aux_sym_6589 => h.pow v aux_sym_6589.1⟩
  have r2 : AuxNs5071 e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, aux_sym_6589, rfl⟩; exact ⟨_, h.map v aux_sym_6589, hf v aux_sym_6589⟩, by rintro _ ⟨v, aux_sym_6589, rfl⟩; rw [aux_sym_9569 e v aux_sym_6589, h.pow v aux_sym_6589]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := aux_sym_199 ζ T W)
    (g := fun j => aux_sym_199 ζ T (W ⊓ LinearMap.ker f) j + aux_sym_199 ζ T' (W.map f) j) fun j _ => by
      rw [aux_sym_199, aux_sym_1009 _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, aux_sym_6589, rfl⟩
      exact ⟨⟨v, aux_sym_6589.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v aux_sym_6589.1, End.mem_eigenspace_iff.1 aux_sym_6589.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, aux_sym_1009 W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold aux_sym_199 at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end aux_sym_5167.AuxNs6291.AuxNs3879
