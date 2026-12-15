module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs2484

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem bij_eq_lem_4 {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (AnalyticZeroFree.zmod_le_lem_58 hn x), ZMod.val_natCast_of_lt (AnalyticZeroFree.zmod_le_lem_58 hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem convex_measure_eq_lem_2132 {n k : ℕ} (hn : n ≤ k) {B : towerBound → ZMod (2 ^ k)} (hB : MatrixLinearNs1134 B) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 hB (bij_eq_lem_4 hn)

theorem convex_measure_le_of_log_zmod_lem_8 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {n k : ℕ} (hn : n ≤ k) (B : towerBound → ZMod (2 ^ k)) :
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      IsMvpolyPolyIdealEqZeroPred12 W B := by
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => (bij_eq_lem_4 hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end ArtinDedekindLSeries.Filter.CoreArithmeticNs2484
