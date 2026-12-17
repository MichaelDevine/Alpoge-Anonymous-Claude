module
public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.Finset.FinsetCardOptionLe7
import Proofs.Finset.FinsetCardProd8
import Proofs.Finset.FinsetCardSum64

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

private lemma prod_eq_lem_6 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J AuxStruct224 Kv : Type} (y : J × aux_sym_4546.AuxStruct297 AuxStruct224 Kv → F) :
    (∏ κ : Fin (j + 1), if aux_sym_4546.AuxNs2220 a κ n then aux_sym_7730 y else 1) = aux_sym_7730 y := by
  obtain ⟨κ, hκ⟩ := aux_sym_4546.aux_exists_lem_180 h
  rcases (show aux_sym_7730 y = 1 ∨ aux_sym_7730 y = 0 by unfold aux_sym_7730 aux_sym_294; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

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
  obtain ⟨aux_sym_3044, hb⟩ := aux_sym_4546.aux_decl_615
  refine ⟨128 * (aux_sym_3044 + 1) ^ 2, ?_⟩
  intro T W a j k Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 ha hW h_step_54597 h_step_23378 h_step_31216
  rcases isEmpty_or_nonempty (Q × J) with aux_sym_8036 | aux_sym_8036
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine AuxNs5492.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert AuxNs5492.comp (T := T) (g := prodDef_5 (Q := Empty) (J := Empty) (AuxStruct224 := Fin j ⊕ AuxStruct224) (Kv := Kv))
      (fun (_ : Q × J × aux_sym_4546.AuxStruct297 AuxStruct224 Kv → F) (k : Empty × Empty × aux_sym_4546.AuxStruct297 (Fin j ⊕ AuxStruct224) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [prodDef_5, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, aux_eq_lem_14101, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => aux_sym_4546.aux_eq_lem_9141 fun i => ?_
    exact (aux_sym_8036.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have h_step_24634 : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨aux_sym_8036.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at aux_sym_5952; omega
    · exact h
  have aux_sym_10106 := aux_le_lem_9235 j
  choose Q₁ J₁ aux_sym_6111 h_step_56065 G Z hQ₁ hJ₁ hG aux_sym_5944 h_step_51366 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J AuxStruct224 Kv hQ aux_sym_5952 ha a0 (hj κ) hW h_step_54597 h_step_31216
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ aux_sym_3044 * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (aux_sym_3044 * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = aux_sym_3044 * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = aux_sym_3044 * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    aux_sym_4546.card_prod_le_lem_5 (Q := Q₁ κ) (J := J₁ κ) (AuxStruct224 := AuxStruct224) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × aux_sym_4546.AuxStruct297 AuxStruct224 Kv) := ⟨(aux_sym_8036.some.1, aux_sym_8036.some.2, aux_sym_4546.aux_sym_47)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (aux_sym_3044 * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (aux_sym_3044 + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (aux_sym_3044 + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (aux_sym_3044 + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have h_step_39980 : card (aux_sym_4546.AuxStruct297 AuxStruct224 Kv) ≤ 2 * (card AuxStruct224 + card Kv + 1) := by simp; omega
    have h_step_38694 : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ aux_sym_3044 ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (aux_sym_3044 * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = aux_sym_3044 * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ aux_sym_3044 * (j + 1) * a * (aux_sym_3044 * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = aux_sym_3044 ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans aux_sym_10106
    let r : (Q × J × aux_sym_4546.AuxStruct297 AuxStruct224 Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × aux_sym_4546.AuxStruct297 AuxStruct224 Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (aux_sym_3044 * (j + 1) * 2 ^ j * a) × aux_sym_4546.AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine aux_sym_4546.of_card_lem_22 (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × aux_sym_4546.AuxStruct297 AuxStruct224 Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, aux_sym_4546.aux_sym_47))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × aux_sym_4546.AuxStruct297 AuxStruct224 Kv)
          ≤ ∑ _κ : Fin (j + 1), aux_sym_3044 ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card AuxStruct224 + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (h_step_38694 κ) h_step_39980
        _ = 2 * aux_sym_3044 ^ 2 * (j + 1) ^ 5 * W * a * (card AuxStruct224 + card Kv + 1) := by simp; ring
        _ ≤ 2 * aux_sym_3044 ^ 2 * (64 * 8 ^ j) * W * a * (card AuxStruct224 + card Kv + 1) := by gcongr
        _ ≤ 128 * (aux_sym_3044 + 1) ^ 2 * 8 ^ j * W * a * (card AuxStruct224 + card Kv + 1) := by
            rw [show 2 * aux_sym_3044 ^ 2 * (64 * 8 ^ j) = 128 * aux_sym_3044 ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := aux_sym_4497.aux_decl_100 fun κ : Fin (j + 1) => (aux_sym_4497.aux_decl_157 (I := Unit) (h_step_51366 κ)).aux_sym_9758
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × aux_sym_4546.AuxStruct297 AuxStruct224 Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (aux_sym_3044 * (j + 1) ^ 5 * 2 ^ j * W * a * (card AuxStruct224 + card Kv + k + 1))
            = aux_sym_3044 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card AuxStruct224 + card Kv + k + 1) := by ring
          _ ≤ aux_sym_3044 * (64 * 8 ^ j) * W * a * (card AuxStruct224 + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (aux_sym_3044 + 1) ^ 2 * 8 ^ j * W * a * (card AuxStruct224 + card Kv + k + 1) := by
            rw [show aux_sym_3044 * (64 * 8 ^ j) = 64 * aux_sym_3044 * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [prod_eq_lem_128]
        refine aux_eq_lem_4920 ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc prodDef_5 (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), aux_sym_7730 (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold prodDef_5
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, aux_sym_7730 (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, prodDef_5 (Z κ x) := by unfold prodDef_5; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if aux_sym_4546.AuxNs2220 a κ (wt fun i => x g (q, i, aux_sym_4546.aux_sym_47)) then aux_sym_7730 (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => aux_sym_5944 κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if aux_sym_4546.AuxNs2220 a κ (wt fun i => x g (q, i, aux_sym_4546.aux_sym_47)) then aux_sym_7730 (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = prodDef_5 x := by
            unfold prodDef_5
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => prod_eq_lem_6 ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le aux_sym_5952)

end
end aux_sym_4249.AuxNs385
