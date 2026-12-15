import Mathlib
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

private theorem card_eq_lem_606 {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem card_eq_lem_350 {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem card_eq_lem_530 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (CardStruct σ n) = Nat.card (CoreArithmeticStruct458 σ n) := by
  have h1 := card_eq_lem_606 (1 - σ).ker (sumDef_608 σ n).range (core_arithmetic_le_lem_1398 σ n hσ)
  have h2 := card_eq_lem_606 (sumDef_608 σ n).ker (1 - σ).range (core_arithmetic_le_lem_2784 σ n hσ)
  have h3 := card_eq_lem_350 (1 - σ)
  have h4 := card_eq_lem_350 (sumDef_608 σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (sumDef_608 σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (sumDef_608 σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((sumDef_608 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sumDef_608 σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (sumDef_608 σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (sumDef_608 σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((sumDef_608 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sumDef_608 σ n).ker) *
      (Nat.card (sumDef_608 σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem core_arithmetic_eq_lem_13598 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    IsCoreArithmeticEqPred2728 σ n ∧ cardDef_8 σ n = 1 := by
  have linear_recurrence_eq_lem_96 : Finite (CardStruct σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (sumDef_608 σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (CoreArithmeticStruct458 σ n) :=
    inferInstanceAs (Finite ((sumDef_608 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sumDef_608 σ n).ker))
  refine ⟨⟨linear_recurrence_eq_lem_96, f1⟩, ?_⟩
  have p : 0 < Nat.card (CardStruct σ n) :=
    haveI : Nonempty (CardStruct σ n) := ⟨0⟩
    Nat.card_pos
  unfold cardDef_8
  rw [← card_eq_lem_530 σ n hσ]
  have : (Nat.card (CardStruct σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
