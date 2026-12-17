module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries3
public import Proofs.Polynomial.PolyAlgHomFinsetNeZero

@[expose] public section

namespace AuxNs3019

noncomputable def auxDef_1610 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  auxDef_11034 A B * polyAlgHomDef_15 (finsetSumDef_109 A B p x) ^ 2 -
    (finsetSumDef_109 A B p x ^ 3 + RatFunc.C (finsetSumDef_87 A p x) * finsetSumDef_109 A B p x +
      RatFunc.C (finsetSumDef_24 A B p x))

theorem aux_iff_lem_653 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    auxDef_11118 A B p x ↔ auxDef_1610 A B p x = 0 := by
  rw [auxDef_1610, sub_eq_zero]
  rfl

theorem finset_sum_eq_lem_82 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    polyAlgHomDef_15 (finsetSumDef_109 A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [finsetSumDef_109, aux_eq_lem_8508, aux_eq_lem_13386, sum_eq_of_finset_lem_3]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (RatFunc.X - RatFunc.C (x k) : RatFunc L) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (x k))
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have h2 : (2 : RatFunc L) * RatFunc.C (x k ^ 3 + A * x k + B) =
      RatFunc.C (2 * (x k ^ 3 + A * x k + B)) := by
    rw [map_mul]
    congr 1
    exact (map_ofNat RatFunc.C 2).symm
  have hd : polyAlgHomDef_15 (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [aux_eq_lem_6037, aux_eq_lem_13386, aux_eq_zero_lem_412, sub_zero]
  rw [aux_eq_lem_8508, aux_eq_lem_4722 _ _ hs, h2, aux_eq_lem_4722 _ _ (pow_ne_zero 2 hs),
    aux_eq_zero_lem_412, aux_eq_zero_lem_412, aux_eq_lem_8310, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end AuxNs3019
