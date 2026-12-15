module

public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

open Classical in
theorem abelian_heights_mem_lem_126 : IsAbelianHeightsEqPred582 := by
  intro matrix_linear_le_lem_250 p _ W _
  have neg_mem (P) (hP : P ∈ nonsingularPoints W) : -P ∈ nonsingularPoints W := by
    by_contra h
    exact matrix_linear_le_lem_250 p W (-P) P h hP (by simpa using abelian_heights_mem_lem_132 W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := nonsingularPoints W
      zero_mem' := abelian_heights_mem_lem_132 W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact matrix_linear_le_lem_250 p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end Corollaries
