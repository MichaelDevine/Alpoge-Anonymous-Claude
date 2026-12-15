module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738
public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcard
import Proofs.CoreArithmetic.CoreArithmeticNs1740SubmoduleMem284
import Proofs.CoreArithmetic.CoreArithmeticNs1740CoreArithmeticEq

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
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma prod_eq_lem_26 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J WittSubspaceNs754 Kv : Type} (y : J × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv → F) :
    (∏ κ : Fin (j + 1), if CoreArithmeticNs1740.ArtinGaloisNs950 a κ n then CoreArithmeticInjNs2 y else 1) = CoreArithmeticInjNs2 y := by
  obtain ⟨κ, hκ⟩ := CoreArithmeticNs1740.core_arithmetic_exists_lem_438 h
  unfold CoreArithmeticInjNs2
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [core_arithmetic_eq_zero_lem_742 q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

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
  obtain ⟨c, H⟩ := CoreArithmeticNs1740.core_arithmetic_exists_lem_400
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (CoreArithmeticNs3216.comp (g := prodDef_10 (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [prodDef_10, core_arithmetic_eq_zero_lem_910, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => CoreArithmeticNs1740.abs_eq_lem_830 fun i => hE.elim (q, i, CoreArithmeticNs1740.arithmeticAction)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have h_le_hyp_6852 : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ CoreArithmeticNs3170 Z mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J WittSubspaceNs754 Kv hQ matrix_eq_zero_lem_168 hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => CoreArithmeticNs1740.prod_eq_lem_254 (Q := Q₁ κ) (J := J₁ κ) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (polynomial_rings_eq_lem_4406 κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, CoreArithmeticNs3170 κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => polynomial_rings_eq_lem_3516 κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := mvpoly_poly_eq_lem_1986 κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine CoreArithmeticNs1740.core_arithmetic_eq_lem_5054 (A := Σ κ, Q₁ κ × J₁ κ × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((CoreArithmeticNs1730.sum_prod_mem_of_mvpoly_poly_lem fun κ => (CoreArithmeticNs1730.convexMeasureDef_16 (core_arithmetic_le_lem_4402 κ)).core_arithmetic_eq_lem_22754 (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × CoreArithmeticNs1740.AlgClosureLoc10 WittSubspaceNs754 Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card WittSubspaceNs754 + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (mvpoly_poly_eq_lem_1986 κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((polynomial_rings_eq_lem_4406 κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, core_arithmetic_le_lem_5868 j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card WittSubspaceNs754 + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, core_arithmetic_le_lem_5868 j]
      _ = _ := by ring
  · rw [prod_eq_lem_438]
    exact core_arithmetic_eq_lem_7614 ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .polynomialRingsDef_42 _]
  · have e : ∀ κ, prodDef_10 (Z κ x) = _ := fun κ => polynomial_rings_exists_lem_690 κ x (h κ)
    simp only [prodDef_10, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod_eq_lem_26 ((card_le_univ _).trans matrix_eq_zero_lem_168) _).symm

end
end PlacedTensorLiouville.PlaquetteModels
