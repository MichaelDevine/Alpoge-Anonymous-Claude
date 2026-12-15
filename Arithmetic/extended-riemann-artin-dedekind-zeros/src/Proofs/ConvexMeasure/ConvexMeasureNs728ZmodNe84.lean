module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeZmodZmod64
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs728

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem zmod_ne_lem_84 {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : towerBound → ZMod Q₂} (hB : MatrixLinearNs1134 B₂) {V : towerBound → ℕ}
    (hV : ∀ o, V o < Q) :
    card_abs_prod_le_lem (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have h_lt_hyp_2012 : V o < Q₂ := by have := hV o; omega
    have core_arithmetic_eq_lem_15176 : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt h_lt_hyp_2012
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [core_arithmetic_eq_lem_15176]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, core_arithmetic_eq_lem_15176]
    push_cast
    ring
  refine le_trans (AnalyticZeroFree.prime_zmod_le_lem_10 himp) ?_
  have hc := AnalyticZeroFree.ConvexMeasureNs540.card_le_lem_816 hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs728
