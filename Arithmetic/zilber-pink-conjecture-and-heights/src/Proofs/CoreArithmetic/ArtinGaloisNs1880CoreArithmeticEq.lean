module
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
open PlacedTensorLiouville MatrixLinearNs370 AnalyticZeroFree.Field

theorem core_arithmetic_eq_lem_5238 {O : Type} [CommRing O] {D : Type} [Fintype D] {sumDef_204 v' q : ℕ} [NeZero sumDef_204] [NeZero v']
    [NeZero q] (hq : q = sumDef_204 * v') (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D q) :
    core_arithmetic_iff_lem_206 b x = core_arithmetic_iff_lem_206 b (IsZmodZmodLePred sumDef_204 x) + (sumDef_204 : O) * core_arithmetic_iff_lem_206 b (zmodDef_248 sumDef_204 v' x) := by
  classical
  simp only [core_arithmetic_iff_lem_206, IsZmodZmodLePred, zmodDef_248, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / sumDef_204 < v' := by
    have h1 : (x c).val < sumDef_204 * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero sumDef_204)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % sumDef_204 : ℕ) : O) + (sumDef_204 : O) * (((x c).val / sumDef_204 : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
