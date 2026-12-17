module

public import Proofs.Finset.FinsetCardSum33

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs821
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G aux_sym_9652 AuxStruct196 L Y P ι : Type} [Fintype H] [Fintype G] [Fintype aux_sym_9652] [Fintype AuxStruct196] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure AuxNs2627 (H G aux_sym_9652 AuxStruct196 L Y : Type) [Fintype H] [Fintype G] [Fintype aux_sym_9652] [Fintype AuxStruct196] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card aux_sym_9652
  slots : 2 * κ ≤ card aux_sym_9652
  log : 2 * card aux_sym_9652 ≤ 2 ^ σ
  bits : card (aux_sym_6424 ⊕ AuxStruct196) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def aux_sym_303 (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma aux_le_lem_4244 (m R σ : ℕ) : m * R + m * (σ + 1) ≤ aux_sym_303 m R σ := by
  rw [aux_sym_303, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : AuxNs6024 H G AuxStruct196 L Y} (hd : aux_sym_5976 1 T.aux_sym_9411) (aux_sym_6589 : ∀ v, aux_sym_5976 1 (T.aux_sym_10369 v)) (hF : AuxNs2627 H G aux_sym_9652 AuxStruct196 L Y κ σ R)
include hF

lemma card_lem_82 {c : (ι → F) → aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F} (hc : ∀ j k, aux_sym_9419 (c · j k)) (s : optionDef_97) :
    aux_sym_5976 (400 * aux_sym_303 (card aux_sym_9652) R σ) fun x => aux_sym_294 (AuxNs2245 κ s (c x)) := by
  refine aux_lem_18852 (card_lem_111 (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := aux_le_lem_4244 (card aux_sym_9652) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card aux_sym_9652 + 1 ≤ 2 * card aux_sym_9652 by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card aux_sym_9652 * R)]

lemma card_eq_lem_113 {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → aux_sym_9652 → F} {val : (ι → F) → aux_sym_9652 → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, aux_sym_9419 (act · j)) (h1 : ∀ j k, aux_sym_9419 (val · j k))
    (h2 : ∀ j k, aux_sym_9419 (out · j k)) : aux_sym_5976 (200000 * aux_sym_303 (card aux_sym_9652) R σ) fun x =>
      aux_sym_294 (∀ i : Fin (2 * κ), out x i = aux_decl_384 (act x · = 1) (val x) i) := by
  have := hF.slots
  refine aux_lem_18852 (aux_lem_24055 ι aux_sym_9652 K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card aux_sym_9652) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [aux_sym_303]; ring

include hd in
lemma card_lem_22 {c : (ι → F) → aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, aux_sym_9419 (c · j k))
    (hs : ∀ j k, aux_sym_9419 (sl · j k)) : aux_sym_5976 (200003 * aux_sym_303 (card aux_sym_9652) R σ) fun x => T.aux_sym_1611 (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, aux_sym_9419 fun x : ι ⊕ aux_sym_9652 × H × L → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  refine aux_lem_18852 (card_sum_lem_7 (B := aux_sym_9652 × H × L) ((aux_lem_26413
    (card_lem_107 fun q : aux_sym_9652 × H × L => aux_sym_8141 ((hc q.1 fail).aux_sym_9758 Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (card_eq_lem_113 hF (K := H × L) (by omega) (fun j => (hc j fail).aux_sym_9758 Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).aux_sym_9758 Sum.inl)).mul (card_prod_lem_3 fun b : aux_sym_9652 => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).aux_sym_9758 Sum.inl, w _]
  · have := aux_le_lem_4244 (card aux_sym_9652) R σ
    have := Nat.mul_le_mul_left (card aux_sym_9652) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card aux_sym_9652) (show 1 ≤ R by omega)
    rw [Fintype.card_prod aux_sym_9652]
    omega

include hd in
lemma card_lem_71 (e : aux_sym_4874 κ H aux_sym_9652 AuxStruct196 L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, aux_sym_9419 (Θ · p)) :
    aux_sym_5976 (card P + 200403 * aux_sym_303 (card aux_sym_9652) R σ) fun x => T.aux_sym_196 e (Θ x) :=
  aux_lem_18852 ((card_lem_107 fun p : P => aux_sym_8141 (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((card_lem_82 hF (fun _ _ => hΘ _) none).mul (card_lem_22 hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include aux_sym_6589 in
lemma card_lem_130 (e : aux_sym_4874 κ H aux_sym_9652 AuxStruct196 L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → aux_sym_9652 → L → F}
    {w : (ι → F) → aux_sym_9652 → (Bool × G) × Y → F} (hΘ : ∀ p, aux_sym_9419 (Θ · p)) (hx : ∀ b l, aux_sym_9419 (x · b l))
    (hw : ∀ b l, aux_sym_9419 (w · b l)) : aux_sym_5976 (200001 * aux_sym_303 (card aux_sym_9652) R σ) fun a => T.aux_sym_118 e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine aux_lem_18852 ((card_eq_lem_113 hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (card_prod_lem_3 fun b : aux_sym_9652 => (aux_sym_6589 v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := aux_le_lem_4244 (card aux_sym_9652) R σ
    have := Nat.mul_le_mul_left (card aux_sym_9652) (show 1 ≤ R by omega)
    omega

omit hF in
include hd aux_sym_6589 in
lemma card_sum_lem_2 (fl : G → Equiv.Perm H) {c : (ι → F) → aux_sym_6424 ⊕ AuxStruct196 → F} {x : (ι → F) → H × L → F} (hc : ∀ k, aux_sym_9419 (c · k))
    (hx : ∀ k, aux_sym_9419 (x · k)) : aux_sym_5976 (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.aux_sym_7739 fl (c a) (x a) u := by
  refine card_sum_lem_7 (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (card_prod_lem_3 fun v : H => (aux_sym_6589 v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (aux_decl_62 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).aux_sym_9758 Sum.inl, (hx k).aux_sym_9758 Sum.inl]
  · rintro (k | k | k); exacts [(hc k).aux_sym_9758 Sum.inl, (hx _).aux_sym_9758 Sum.inl, aux_sym_9419.aux_sym_353 _]

include hd aux_sym_6589 in
lemma card_lem_105 (fl : G → Equiv.Perm H) (s : optionDef_97) {X : (ι → F) → aux_sym_9652 → H × L → F} (hX : ∀ b k, aux_sym_9419 (X · b k)) :
    aux_sym_5976 (402 * aux_sym_303 (card aux_sym_9652) R σ) fun a => T.aux_sym_10171 fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, aux_sym_9419 fun x : ι ⊕ aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196) → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  refine (card_sum_lem_7 (B := aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196)) ((card_lem_82 hF (fun j k => w (j, k)) s).mul
    (card_prod_lem_3 fun b : aux_sym_9652 => card_sum_lem_2 hd aux_sym_6589 fl (fun k => w (b, k)) fun k => (hX b k).aux_sym_9758 Sum.inl))).mono ?_ fun a => ?_
  · have := aux_le_lem_4244 (card aux_sym_9652) R σ
    have := Nat.mul_le_mul_left (card aux_sym_9652) (show card (aux_sym_6424 ⊕ AuxStruct196) ≤ R by omega)
    have := Nat.mul_le_mul_left (card aux_sym_9652) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod aux_sym_9652]
    omega
  · rw [AuxNs6024.aux_sym_10171, ← sum_eq_lem_59]; rfl

end
end aux_sym_4249.AuxNs385.AuxNs821
