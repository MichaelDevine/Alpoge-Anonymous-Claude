module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CoreArithmeticNs1872
variable (𝓛 : CoreArithmeticNs1872)

def log_card_sum_le_lem (A B : 𝓛.MatrixLinearNs1282) (t : Fin (𝓛.H + 2)) : 𝓛.MatrixLinearNs1282 := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma core_arithmetic_iff_lem_796 (c : Fin (𝓛.H + 1)) (s s' : 𝓛.MatrixLinearNs1282) :
    (𝓛.coreArithmeticDef_2722 c s).2 = (𝓛.coreArithmeticDef_2722 c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma core_arithmetic_iff_lem_480 (A B : 𝓛.MatrixLinearNs1282) (sg : Fin (𝓛.H + 2) → 𝓛.MatrixLinearNs1282) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).2 = (𝓛.coreArithmeticDef_2722 c (sg c.succ)).2) ↔ sg = 𝓛.log_card_sum_le_lem A B := by
  simp only [core_arithmetic_iff_lem_796]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold log_card_sum_le_lem
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [log_card_sum_le_lem]
    · funext g p; simp [log_card_sum_le_lem, p.1.1.2]
    · have coeff_ne_zero_of_val_lem := Fin.val_ne_of_ne hp
      simp only [log_card_sum_le_lem, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma core_arithmetic_eq_lem_18232 (A B : 𝓛.MatrixLinearNs1282) (c : Fin (𝓛.H + 1)) :
    (𝓛.coreArithmeticDef_2722 c (𝓛.log_card_sum_le_lem A B c.castSucc)).1 = (𝓛.coreArithmeticDef_2722 c A).1 := by
  funext g p; simp [coreArithmeticDef_2722, log_card_sum_le_lem]

lemma core_arithmetic_eq_lem_10182 (A B : 𝓛.MatrixLinearNs1282) (c : Fin (𝓛.H + 1)) :
    (𝓛.coreArithmeticDef_2722 c (𝓛.log_card_sum_le_lem A B c.succ)).1 = (𝓛.coreArithmeticDef_2722 c B).1 := by
  funext g p; simp [coreArithmeticDef_2722, log_card_sum_le_lem]

lemma prod_eq_of_sum_lem_18 (A B : 𝓛.MatrixLinearNs1282) (G : Fin (𝓛.H + 1) → 𝓛.coreArithmeticDef_1790 → 𝓛.coreArithmeticDef_1790 → ConvexMeasureNs1494) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.MatrixLinearNs1282, propIndicator (sg 0 = A) * propIndicator (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).1 (𝓛.coreArithmeticDef_2722 c (sg c.succ)).1 *
        propIndicator ((𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).2 = (𝓛.coreArithmeticDef_2722 c (sg c.succ)).2) =
      ∏ c, G c (𝓛.coreArithmeticDef_2722 c A).1 (𝓛.coreArithmeticDef_2722 c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.MatrixLinearNs1282, propIndicator (sg 0 = A) * propIndicator (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).1 (𝓛.coreArithmeticDef_2722 c (sg c.succ)).1 *
        propIndicator ((𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).2 = (𝓛.coreArithmeticDef_2722 c (sg c.succ)).2) =
      propIndicator (sg = 𝓛.log_card_sum_le_lem A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).1 (𝓛.coreArithmeticDef_2722 c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_eq_lem_438, tensor_liouville_eq_zero_lem_10, mul_comm (∏ c, _), ← mul_assoc, tensor_liouville_eq_zero_lem_10,
      core_arithmetic_eq_lem_7614 (𝓛.core_arithmetic_iff_lem_480 A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_exists_lem_338]
  simp only [core_arithmetic_eq_lem_18232, core_arithmetic_eq_lem_10182]
end CoreArithmeticNs1872

end
end PlacedTensorLiouville.PlaquetteModels
