import Mathlib
import Proofs.CoreArithmetic.DeductionSum608

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

theorem core_arithmetic_eq_lem_18576 (n : ℕ) (hn : 0 < n) :
    IsCoreArithmeticEqPred2728 (1 : AddMonoid.End ℤ) n ∧ cardDef_8 (1 : AddMonoid.End ℤ) n = n := by
  have det_exists_lem_30 : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, sumDef_608 (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [sumDef_608, Finset.sum_apply]
  have hrange : (sumDef_608 (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have h_eq_hyp_3166 : (sumDef_608 (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show sumDef_608 (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (CardStruct (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [det_exists_lem_30, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (CoreArithmeticStruct458 (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [h_eq_hyp_3166, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold cardDef_8
  rw [c0, c1]
  simp

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
