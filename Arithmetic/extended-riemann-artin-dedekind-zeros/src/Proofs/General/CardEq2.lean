import Mathlib
import Proofs.Finset.FinsetCardSum87
import Proofs.Finset.FinsetEq14

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private theorem card_eq_lem_190 {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem card_eq_lem_102 {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem card_eq_lem_156 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (auxDef_6 σ n) = Nat.card (auxDef_12638 σ n) := by
  have h1 := card_eq_lem_190 (1 - σ).ker (finsetSumDef_149 σ n).range (aux_le_lem_2036 σ n hσ)
  have h2 := card_eq_lem_190 (finsetSumDef_149 σ n).ker (1 - σ).range (aux_le_lem_4243 σ n hσ)
  have h3 := card_eq_lem_102 (1 - σ)
  have h4 := card_eq_lem_102 (finsetSumDef_149 σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (finsetSumDef_149 σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (finsetSumDef_149 σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((finsetSumDef_149 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (finsetSumDef_149 σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (finsetSumDef_149 σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (finsetSumDef_149 σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((finsetSumDef_149 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (finsetSumDef_149 σ n).ker) *
      (Nat.card (finsetSumDef_149 σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem aux_eq_lem_8756 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    auxDef_12612 σ n ∧ cardDef_7 σ n = 1 := by
  have aux_sym_1305 : Finite (auxDef_6 σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (finsetSumDef_149 σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (auxDef_12638 σ n) :=
    inferInstanceAs (Finite ((finsetSumDef_149 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (finsetSumDef_149 σ n).ker))
  refine ⟨⟨aux_sym_1305, f1⟩, ?_⟩
  have p : 0 < Nat.card (auxDef_6 σ n) :=
    haveI : Nonempty (auxDef_6 σ n) := ⟨0⟩
    Nat.card_pos
  unfold cardDef_7
  rw [← card_eq_lem_156 σ n hσ]
  have : (Nat.card (auxDef_6 σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end AuxNs3193

end AuxNs3766

end AuxNs288
