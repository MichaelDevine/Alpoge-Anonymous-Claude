import Mathlib
import Proofs.Finset.FinsetCardSum87

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

theorem aux_eq_lem_12003 (n : ℕ) (hn : 0 < n) :
    auxDef_12612 (1 : AddMonoid.End ℤ) n ∧ cardDef_7 (1 : AddMonoid.End ℤ) n = n := by
  have aux_sym_5181 : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, finsetSumDef_149 (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [finsetSumDef_149, Finset.sum_apply]
  have hrange : (finsetSumDef_149 (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have h_step_18086 : (finsetSumDef_149 (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show finsetSumDef_149 (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (auxDef_6 (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [aux_sym_5181, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (auxDef_12638 (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [h_step_18086, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold cardDef_7
  rw [c0, c1]
  simp

end AuxNs3193

end AuxNs3766

end AuxNs288
