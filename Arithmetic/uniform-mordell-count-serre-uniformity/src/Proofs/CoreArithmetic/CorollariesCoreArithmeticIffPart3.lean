module
public import Proofs.AbelianHeights.CorollariesPolyDeriv4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNePart9

@[expose] public section

namespace Corollaries

noncomputable def IsCoreArithmeticIffPred22 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  abelianHeightsDef_666 A B * polyDerivDef_4 (sumDef_472 A B p x) ^ 2 -
    (sumDef_472 A B p x ^ 3 + RatFunc.C (sumDef_382 A p x) * sumDef_472 A B p x +
      RatFunc.C (sumDef_136 A B p x))

theorem core_arithmetic_iff_lem_364 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    IsAbelianHeightsEqPred914 A B p x ↔ IsCoreArithmeticIffPred22 A B p x = 0 := by
  rw [IsCoreArithmeticIffPred22, sub_eq_zero]
  rfl

theorem sum_mem_lem_1050 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    polyDerivDef_4 (sumDef_472 A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [sumDef_472, core_arithmetic_eq_lem_13242, core_arithmetic_eq_zero_lem_864, sum_mem_lem_32]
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
  have hd : polyDerivDef_4 (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [core_arithmetic_eq_lem_9406, core_arithmetic_eq_zero_lem_864, core_arithmetic_eq_zero_lem_216, sub_zero]
  rw [core_arithmetic_eq_lem_13242, core_arithmetic_eq_lem_7224 _ _ hs, h2, core_arithmetic_eq_lem_7224 _ _ (pow_ne_zero 2 hs),
    core_arithmetic_eq_zero_lem_216, core_arithmetic_eq_zero_lem_216, core_arithmetic_eq_lem_12900, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end Corollaries
