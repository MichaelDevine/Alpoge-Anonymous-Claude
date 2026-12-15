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

def log_card_sum_le_lem (A B : 𝓛.MatrixLinearNs1282) (t : Fin (𝓛.H + 2)) : 𝓛.MatrixLinearNs1282 :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma core_arithmetic_iff_lem_796 (c : Fin (𝓛.H + 1)) (s s' : 𝓛.MatrixLinearNs1282) :
    (𝓛.coreArithmeticDef_2722 c s).2 = (𝓛.coreArithmeticDef_2722 c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [coreArithmeticDef_2722, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma core_arithmetic_iff_lem_480 (A B : 𝓛.MatrixLinearNs1282) (sg : Fin (𝓛.H + 2) → 𝓛.MatrixLinearNs1282) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).2 = (𝓛.coreArithmeticDef_2722 c (sg c.succ)).2) ↔
    sg = 𝓛.log_card_sum_le_lem A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.core_arithmetic_iff_lem_796 c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [log_card_sum_le_lem]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.core_arithmetic_iff_lem_796 c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [log_card_sum_le_lem]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [log_card_sum_le_lem, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma prod_eq_of_sum_lem_18 (A B : 𝓛.MatrixLinearNs1282) (G : Fin (𝓛.H + 1) → 𝓛.coreArithmeticDef_1790 → 𝓛.coreArithmeticDef_1790 → ConvexMeasureNs1494) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.MatrixLinearNs1282, propIndicator (sg 0 = A) * propIndicator (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).1 (𝓛.coreArithmeticDef_2722 c (sg c.succ)).1 *
        propIndicator ((𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).2 = (𝓛.coreArithmeticDef_2722 c (sg c.succ)).2) =
      ∏ c, G c (𝓛.coreArithmeticDef_2722 c A).1 (𝓛.coreArithmeticDef_2722 c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, prod_eq_lem_438, ← mul_assoc, mul_right_comm,
    tensor_liouville_eq_zero_lem_10, tensor_liouville_eq_zero_lem_10, core_arithmetic_eq_lem_7614 (𝓛.core_arithmetic_iff_lem_480 A B sg)]
  rw [sum_exists_lem_338]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [coreArithmeticDef_2722, log_card_sum_le_lem]
end CoreArithmeticNs1872

end
end PlacedTensorLiouville.PlaquetteModels
