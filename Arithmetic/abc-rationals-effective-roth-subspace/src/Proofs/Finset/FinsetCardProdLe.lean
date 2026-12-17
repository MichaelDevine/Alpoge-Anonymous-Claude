module

public import Proofs.Finset.FinsetCardSumDefs2
public import Proofs.Finset.FinsetCardOptionLe3
import Proofs.Finset.FinsetCardProd2
import Proofs.Finset.FinsetCardProd

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

private lemma aux_le_lem_9235 (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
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

private lemma prod_eq_lem_6 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J AuxStruct224 Kv : Type} (y : J × aux_sym_4546.AuxStruct297 AuxStruct224 Kv → F) :
    (∏ κ : Fin (j + 1), if aux_sym_4546.AuxNs2220 a κ n then aux_sym_7730 y else 1) = aux_sym_7730 y := by
  obtain ⟨κ, hκ⟩ := aux_sym_4546.aux_exists_lem_180 h
  unfold aux_sym_7730
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [aux_sym_7818 q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem card_le_lem_93 : ∃ c, ∀ (T W a j k : ℕ) (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card AuxStruct224 + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (aux_sym_8606 : (zmodDef T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → aux_sym_8606 S) ∧
      AuxNs5492 (c * 8 ^ j * W * a * (card AuxStruct224 + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card AuxStruct224 + card Kv + 1))
        (fun x : zmodDef T → Q × J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F =>
          aux_sym_294 (aux_sym_8606 fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * prodDef_5 x)
        (prodDef_5 (Q := Q') (J := J') (AuxStruct224 := Fin j ⊕ AuxStruct224) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := aux_sym_4546.aux_decl_615
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × aux_sym_4546.AuxStruct297 AuxStruct224 Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (AuxNs5492.comp (g := prodDef_5 (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [prodDef_5, aux_eq_lem_14101, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => aux_sym_4546.aux_eq_lem_9141 fun i => hE.elim (q, i, aux_sym_4546.aux_sym_47)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have h_step_24634 : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ aux_sym_8606 Z aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J AuxStruct224 Kv hQ aux_sym_5952 hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => aux_sym_4546.card_prod_le_lem_5 (Q := Q₁ κ) (J := J₁ κ) (AuxStruct224 := AuxStruct224) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (aux_sym_6691 κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, aux_sym_8606 κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => aux_sym_5404 κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := aux_sym_8407 κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine aux_sym_4546.of_card_lem_22 (A := Σ κ, Q₁ κ × J₁ κ × aux_sym_4546.AuxStruct297 AuxStruct224 Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((aux_sym_4497.aux_decl_100 fun κ => (aux_sym_4497.aux_decl_157 (aux_sym_7089 κ)).aux_sym_9758 (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × aux_sym_4546.AuxStruct297 AuxStruct224 Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card AuxStruct224 + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (aux_sym_8407 κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((aux_sym_6691 κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card AuxStruct224 + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card AuxStruct224 + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, aux_le_lem_9235 j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card AuxStruct224 + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card AuxStruct224 + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, aux_le_lem_9235 j]
      _ = _ := by ring
  · rw [prod_eq_lem_128]
    exact aux_eq_lem_4920 ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .aux_sym_353 _]
  · have e : ∀ κ, prodDef_5 (Z κ x) = _ := fun κ => aux_sym_9087 κ x (h κ)
    simp only [prodDef_5, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod_eq_lem_6 ((card_le_univ _).trans aux_sym_5952) _).symm

end
end aux_sym_4249.AuxNs385
