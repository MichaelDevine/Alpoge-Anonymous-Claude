module

public import Proofs.Finset.FinsetCardOption23
import Proofs.Matrix.MatrixFinsetCardEq2
import Proofs.Finset.FinsetCardSumLe7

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
namespace AuxNs1185

lemma card_le_lem_141 (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have h0 : 0 < card D := Fintype.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := D × Fin (card P / card D + 1))
    (by simpa using (Nat.lt_mul_div_succ _ h0).le)
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (card_le_card_of_injOn (t := univ) (fun p => (e p).2) (fun _ _ => mem_univ _)
      fun p hp q hq r => e.injective (Prod.ext ?_ r)).trans (by simp)
    exact (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  have := Nat.mul_div_le (card P) (card D)
  exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_add]; omega)

def aux_sym_7575 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma aux_mono_lem_29 (a : ℕ) : Monotone (aux_sym_7575 a) := monotone_nat_of_le_succ fun l => by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => simp only [aux_sym_7575, pow_succ]; nlinarith [Nat.zero_le (a * 2 ^ l)]

lemma aux_le_lem_2402 {a n l : ℕ} (h : aux_sym_7575 a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => omega
  | succ l => rw [pow_succ, ← mul_assoc]; simp only [aux_sym_7575] at h; omega

lemma aux_lem_4866 (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), aux_sym_7575 a m ≤ n ∧ n < aux_sym_7575 a (m + 1) ↔ l = m := by
  by_cases h : n ≤ 2 ^ j * a
  swap; · exact ⟨0, (absurd · h)⟩
  have hj : n < aux_sym_7575 a (j + 1) := by rw [aux_sym_7575, mul_comm]; omega
  have ex : ∃ l, n < aux_sym_7575 a (l + 1) := ⟨j, hj⟩
  have h1 := Nat.find_spec ex
  have h2 : aux_sym_7575 a (Nat.find ex) ≤ n := by
    rcases e : Nat.find ex with _ | l
    exacts [Nat.zero_le _, not_lt.1 (Nat.find_min ex (by omega))]
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex hj)⟩, fun _ m => ⟨fun k => Fin.ext ?_, ?_⟩⟩
  · have := (aux_mono_lem_29 a).reflect_lt (k.1.trans_lt h1)
    have := Nat.find_min' ex k.2
    simp only; omega
  · rintro rfl; exact ⟨h2, h1⟩

variable [Val]

lemma card_lt_lem_5 {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → aux_sym_7418} (r : J → ι) (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ)
    (aux_sym_5952 : card J < 2 ^ w) (hn : n < 2 ^ w) :
    aux_sym_5976 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Option (Fin w) → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have hw : ∀ x : ι → F, aux_sym_8261 (aux_sym_7789 w (wt fun j => x (r j))) = wt fun j => x (r j) := fun x =>
    aux_sym_845 ((card_le_univ _).trans_lt aux_sym_5952)
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_lem_26413 (card_eq_lem_179 (fun j => aux_sym_9419.aux_sym_353 (.inl (r j))) fun i => v (some i))
    (ZmodFinsetNs5.aux_iff_lem_1013 w (fun i => v (some i)) (fun i => aux_sym_9419.const (aux_sym_7789 w n i)) (aux_sym_9419.const 0) (v none))).mul
    (aux_eq_lem_4352 (v none) (aux_lem_20789 h .inl) (aux_lem_20789 h' .inl)))) (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, aux_sym_845 hn]
  have e : ∀ u : Option (Fin w) → F, ((aux_sym_8261 fun i => u (some i)) = wt (fun j => x (r j)) ∧
      (u none = 1 ↔ (aux_sym_8261 fun i => u (some i)) < n)) ↔
      u = fun t => t.elim (aux_sym_294 (wt (fun j => x (r j)) < n)) (aux_sym_7789 w (wt fun j => x (r j))) := fun u => by
    refine ⟨fun ⟨a, b⟩ => funext ?_, ?_⟩
    · rintro (_ | i)
      exacts [aux_iff_lem_858.2 (a ▸ b), congrFun (aux_sym_4108 a) i]
    · rintro rfl
      exact ⟨hw x, aux_sym_9302.trans (iff_of_eq (congrArg (· < n) (hw x).symm))⟩
  simp only [e, sum_eq_lem_921, Option.elim_none, aux_sym_9302]

theorem aux_sym_10485 : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      AuxNs3215 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := aux_sym_281
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k aux_sym_5952 hk hD => ?_⟩
  have a0 : 0 < a := Fintype.card_pos.trans_le hD
  have split : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_comm a, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ l.2)]
  have small : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l =>
    split l ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  choose P _ ν hP inj aux_sym_10171 using fun l : Fin (j + 1) =>
    hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (split l ▸ aux_sym_5952) ((small l).trans hk)
  replace hP : ∀ l, card (P l) ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := fun l => (hP l).trans (by gcongr; omega)
  choose col hcol using fun l => card_le_lem_141 (P l) D
  choose sc aux_sym_9897 using aux_lem_4866 a j
  have hw : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S => (card_le_univ _).trans aux_sym_5952
  have aux_sym_3054 : ∀ S : J → F, aux_sym_7575 a (sc (wt S)) ≤ wt S ∧ wt S ≤ a * 2 ^ (sc (wt S) : ℕ) := fun S =>
    ((aux_sym_9897 _ (hw S) _).2 rfl).imp_right Nat.le_of_lt_succ
  refine ⟨Σ l, P l, inferInstance, fun S i => ⟨sc (wt S), ν _ S i⟩, fun p => col _ p.2, ?_,
    ⟨fun S _ i hi i' hi' e => inj _ S (aux_sym_3054 S).2 hi hi' (by simpa using e), ?_⟩, fun S d => ?_⟩
  · rw [Fintype.card_sigma]
    refine (sum_le_sum fun l _ => hP l).trans ?_
    rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq le_rfl]
    calc c * (j + 1) * (a * ((2 ^ (j + 1) - 1) / (2 - 1))) ≤ c * (j + 1) * (a * (2 ^ j * 2)) := by gcongr; omega
      _ = 2 * c * (j + 1) * (2 ^ j * a) := by ring
      _ ≤ _ := by gcongr; omega
  swap
  · have h1 : #{i | S i = 1 ∧ col _ (ν (sc (wt S)) S i) = d} ≤ #{p | col (sc (wt S)) p = d} :=
      card_le_card_of_injOn (ν _ S) (fun i hi => by simpa using (mem_filter.1 hi).2.2)
        fun i hi i' hi' e => inj _ S (aux_sym_3054 S).2 (mem_filter.1 hi).2.1 (mem_filter.1 hi').2.1 e
    refine (Nat.mul_le_mul_left _ h1).trans ((hcol _ d).trans ?_)
    have h2 := (hP _).trans (Nat.mul_le_mul_left _ (aux_le_lem_2402 (aux_sym_3054 S).1))
    have h3 : a ≤ (j + 1) * (2 * wt S + a) := by nlinarith
    nlinarith [Nat.zero_le (c * ((j + 1) * (2 * wt S + a)))]
  obtain ⟨M, hM⟩ : ∃ M, M = (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := ⟨_, rfl⟩
  have aux_sym_3759 : 0 < 2 ^ j * a := by positivity
  have aux_sym_3979 : c * M = c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by rw [hM]; ring
  have zero : ∀ l, aux_sym_5976 (c * M) fun x : J ⊕ (J ⊕ Σ l, P l) × Kv → F =>
      aux_sym_294 (∀ (p : P l) k, x (.inr (.inr ⟨l, p⟩, k)) = 0) := fun l =>
    aux_lem_18852 (card_lem_107 fun p : P l => card_lem_107 fun k : Kv =>
      have v := aux_sym_9419.aux_sym_353 (ι := J ⊕ (J ⊕ Σ l, P l) × Kv) (.inr (.inr ⟨l, p⟩, k))
      aux_sym_8141 v v v fun u _ _ => u = 0)
      (aux_sym_3979 ▸ Nat.mul_le_mul ((hP l).trans (Nat.mul_le_mul_left _ (small l))) (by omega))
  have fill := fun l : Fin (j + 1) => aux_lem_18852 (s' := c * M) (aux_lem_20789 (κ := J ⊕ (J ⊕ Σ l, P l) × Kv) (aux_sym_10171 l)
    (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) (by rw [split, aux_sym_3979]; gcongr <;> omega)
  have hk' : 2 ^ j * a + 1 < 2 ^ (k + 2) := by have := Nat.two_pow_pos k; rw [pow_add]; omega
  have ht : ∀ l : Fin (j + 1), aux_sym_7575 a (l + 1) < 2 ^ (k + 2) := fun l => by have := small l; rw [aux_sym_7575]; omega
  have h_step_45713 : card J + (k + 2) + 1 ≤ 4 * M := by
    have h1 : 2 ^ j * a * (k + 1) ≤ M := by
      rw [hM]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ j.succ_pos) (by omega)
    nlinarith [Nat.zero_le (2 ^ j * a * k), Nat.le_mul_of_pos_left k aux_sym_3759]
  refine aux_lem_33111 (aux_lem_18852 (card_prod_lem_3 fun l : Fin (j + 1) => card_lt_lem_5 Sum.inl (card_lt_lem_5 Sum.inl (zero l) (fill l)
    (w := k + 2) (by omega) ((aux_mono_lem_29 a (Nat.le_succ _)).trans_lt (ht l))) (zero l) (by omega) (ht l)) ?_) fun x => ?_
  · rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (show _ ≤ (210 * c + 88000) * M by linarith)).trans (le_of_eq ?_)
    rw [hM]; ring
  simp only [Sum.map_inl, Sum.map_inr, Prod.map_apply, id, true_and, Sigma.forall, prod_eq_lem_133 (J := Fin (j + 1))]
  generalize hS : (fun j => x (.inl j)) = S
  simp only [congrFun hS]
  refine prod_congr rfl fun l _ => ?_
  by_cases hl : sc (wt S) = l
  · subst hl
    have h1 : wt S < aux_sym_7575 a (sc (wt S) + 1) := Nat.lt_succ_of_le (aux_sym_3054 S).2
    simp [aux_sym_864, (aux_sym_3054 S).2, h1, (aux_sym_3054 S).1.not_gt]
  · have e : ∀ v (p : P l), aux_sym_864 S (fun i => (⟨sc (wt S), ν _ S i⟩ : Σ l, P l)) v ⟨l, p⟩ = 0 := fun v p =>
      aux_eq_zero_lem_360 fun i _ e => hl (congrArg Sigma.fst e)
    simp only [e]
    split_ifs with h1 h2
    exacts [rfl, absurd ((aux_sym_9897 _ (hw S) l).1 ⟨not_lt.1 h2, h1⟩) hl, rfl]

end AuxNs1185
end
end aux_sym_4249.AuxNs385
