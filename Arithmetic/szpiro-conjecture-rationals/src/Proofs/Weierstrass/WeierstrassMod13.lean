module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

open Classical in
theorem aux_lem_28397 : auxDef_6896 := by
  intro aux_sym_1264 p _ W _
  have neg_mem (P) (hP : P ∈ nonsingularPoints_2 W) : -P ∈ nonsingularPoints_2 W := by
    by_contra h
    exact aux_sym_1264 p W (-P) P h hP (by simpa using mem_of_weierstrass_lem_2 W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := nonsingularPoints_2 W
      zero_mem' := mem_of_weierstrass_lem_2 W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact aux_sym_1264 p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end AuxNs3019
