module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcardPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1740SubmoduleMem284Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1740CoreArithmeticEqPart2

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
attribute [local instance] Val.witt_subspace_exists_lem_2

private lemma core_arithmetic_le_lem_5868 (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma prod_eq_lem_26 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J WittSubspaceNs754 Kv : Type} (y : J × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv → F) :
    (∏ κ : Fin (j + 1), if CoreArithmeticNs1740.ArtinGaloisNs950 a κ n then CoreArithmeticInjNs2 y else 1) = CoreArithmeticInjNs2 y := by
  obtain ⟨κ, hκ⟩ := CoreArithmeticNs1740.core_arithmetic_exists_lem_438 h
  rcases (show CoreArithmeticInjNs2 y = 1 ∨ CoreArithmeticInjNs2 y = 0 by unfold CoreArithmeticInjNs2 propIndicator; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

theorem core_arithmetic_exists_lem_290 : ∃ c, ∀ (T W a j k : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card WittSubspaceNs754 + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (CoreArithmeticNs3170 : (BitHypercube T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → CoreArithmeticNs3170 S) ∧
      CoreArithmeticNs3216 (c * 8 ^ j * W * a * (card WittSubspaceNs754 + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card WittSubspaceNs754 + card Kv + 1))
        (fun x : BitHypercube T → Q × J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F =>
          propIndicator (CoreArithmeticNs3170 fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * prodDef_10 x)
        (prodDef_10 (Q := Q') (J := J') (WittSubspaceNs754 := Fin j ⊕ WittSubspaceNs754) (Kv := Kv)) := by
  obtain ⟨IsCoreArithmeticLtPred24, hb⟩ := CoreArithmeticNs1740.core_arithmetic_exists_lem_400
  refine ⟨128 * (IsCoreArithmeticLtPred24 + 1) ^ 2, ?_⟩
  intro T W a j k Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 ha hW h_norm_le_hyp_174 h_step_hyp_26426 h_step_hyp_35408
  rcases isEmpty_or_nonempty (Q × J) with coeff_ne_zero_of_val_lem | coeff_ne_zero_of_val_lem
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine CoreArithmeticNs3216.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert CoreArithmeticNs3216.comp (T := T) (g := prodDef_10 (Q := Empty) (J := Empty) (WittSubspaceNs754 := Fin j ⊕ WittSubspaceNs754) (Kv := Kv))
      (fun (_ : Q × J × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv → F) (k : Empty × Empty × CoreArithmeticNs1740.AlgClosureLoc10 (Fin j ⊕ WittSubspaceNs754) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [prodDef_10, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, core_arithmetic_eq_zero_lem_910, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => CoreArithmeticNs1740.abs_eq_lem_830 fun i => ?_
    exact (coeff_ne_zero_of_val_lem.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have h_le_hyp_6852 : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨coeff_ne_zero_of_val_lem.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at matrix_eq_zero_lem_168; omega
    · exact h
  have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_5868 j
  choose Q₁ J₁ mvpolyPolyLogDef_4 h_step_hyp_63304 G Z hQ₁ hJ₁ hG IsConvexMeasureExistsPred82 h_step_hyp_58062 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J WittSubspaceNs754 Kv hQ matrix_eq_zero_lem_168 ha a0 (hj κ) hW h_norm_le_hyp_174 h_step_hyp_35408
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ IsCoreArithmeticLtPred24 * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (IsCoreArithmeticLtPred24 * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = IsCoreArithmeticLtPred24 * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = IsCoreArithmeticLtPred24 * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    CoreArithmeticNs1740.prod_eq_lem_254 (Q := Q₁ κ) (J := J₁ κ) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv) := ⟨(coeff_ne_zero_of_val_lem.some.1, coeff_ne_zero_of_val_lem.some.2, CoreArithmeticNs1740.arithmeticAction)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (IsCoreArithmeticLtPred24 * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (IsCoreArithmeticLtPred24 + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (IsCoreArithmeticLtPred24 + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (IsCoreArithmeticLtPred24 + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have h_step_hyp_45284 : card (CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv) ≤ 2 * (card WittSubspaceNs754 + card Kv + 1) := by simp; omega
    have h_le_hyp_10838 : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ IsCoreArithmeticLtPred24 ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (IsCoreArithmeticLtPred24 * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = IsCoreArithmeticLtPred24 * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ IsCoreArithmeticLtPred24 * (j + 1) * a * (IsCoreArithmeticLtPred24 * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = IsCoreArithmeticLtPred24 ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans core_arithmetic_eq_lem_23628
    let r : (Q × J × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (IsCoreArithmeticLtPred24 * (j + 1) * 2 ^ j * a) × CoreArithmeticNs1740.AlgClosureLoc10 (Fin j ⊕ WittSubspaceNs754) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine CoreArithmeticNs1740.core_arithmetic_eq_lem_5054 (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, CoreArithmeticNs1740.arithmeticAction))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv)
          ≤ ∑ _κ : Fin (j + 1), IsCoreArithmeticLtPred24 ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card WittSubspaceNs754 + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (h_le_hyp_10838 κ) h_step_hyp_45284
        _ = 2 * IsCoreArithmeticLtPred24 ^ 2 * (j + 1) ^ 5 * W * a * (card WittSubspaceNs754 + card Kv + 1) := by simp; ring
        _ ≤ 2 * IsCoreArithmeticLtPred24 ^ 2 * (64 * 8 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + 1) := by gcongr
        _ ≤ 128 * (IsCoreArithmeticLtPred24 + 1) ^ 2 * 8 ^ j * W * a * (card WittSubspaceNs754 + card Kv + 1) := by
            rw [show 2 * IsCoreArithmeticLtPred24 ^ 2 * (64 * 8 ^ j) = 128 * IsCoreArithmeticLtPred24 ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := CoreArithmeticNs1730.sum_prod_mem_of_mvpoly_poly_lem fun κ : Fin (j + 1) => (CoreArithmeticNs1730.convexMeasureDef_16 (I := Unit) (h_step_hyp_58062 κ)).core_arithmetic_eq_lem_22754
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (IsCoreArithmeticLtPred24 * (j + 1) ^ 5 * 2 ^ j * W * a * (card WittSubspaceNs754 + card Kv + k + 1))
            = IsCoreArithmeticLtPred24 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + k + 1) := by ring
          _ ≤ IsCoreArithmeticLtPred24 * (64 * 8 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (IsCoreArithmeticLtPred24 + 1) ^ 2 * 8 ^ j * W * a * (card WittSubspaceNs754 + card Kv + k + 1) := by
            rw [show IsCoreArithmeticLtPred24 * (64 * 8 ^ j) = 64 * IsCoreArithmeticLtPred24 * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [prod_eq_lem_438]
        refine core_arithmetic_eq_lem_7614 ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc prodDef_10 (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), CoreArithmeticInjNs2 (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold prodDef_10
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, CoreArithmeticInjNs2 (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, prodDef_10 (Z κ x) := by unfold prodDef_10; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if CoreArithmeticNs1740.ArtinGaloisNs950 a κ (wt fun i => x g (q, i, CoreArithmeticNs1740.arithmeticAction)) then CoreArithmeticInjNs2 (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => IsConvexMeasureExistsPred82 κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if CoreArithmeticNs1740.ArtinGaloisNs950 a κ (wt fun i => x g (q, i, CoreArithmeticNs1740.arithmeticAction)) then CoreArithmeticInjNs2 (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = prodDef_10 x := by
            unfold prodDef_10
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => prod_eq_lem_26 ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le matrix_eq_zero_lem_168)

end
end PlacedTensorLiouville.PlaquetteModels
