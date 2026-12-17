module

public import Proofs.Finset.FinsetCardOption90
import Proofs.Finset.FinsetCardSum78

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209

private lemma aux_le_lem_5607 {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma card_sum_le_lem_26 (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM aux_sym_6589 c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine aux_le_lem_5607 _ _ (fun _ => hM _) fun i j hij => aux_sym_6589 _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma aux_sym_6047.aux_decl_249 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (aux_sym_10871 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      aux_sym_8261 (fun b => x (σ x p, aux_sym_10871 b)) ≤ aux_sym_8261 fun b => x (σ x q, aux_sym_10871 b)) ∧
    aux_sym_6047 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := sum_eq_lem_630 (τ := τ) aux_sym_10871 (n := n) (by omega)
  have hN : aux_sym_5976 _ (AuxNs1204 (n := n + 1) aux_sym_10871) := aux_lem_33111 (card_sum_lem_7 (hL.mul ((of_card_lem_8 (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (aux_lem_20789 hN rr).mono ?_ fun x => aux_eq_lem_4920 ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma aux_sym_6047.aux_sym_3944 {A C I aux_sym_491 aux_sym_9112 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype aux_sym_491]
    [Fintype aux_sym_9112] {N q τ : ℕ} (aux_sym_2220 : A × C ≃ I) (ac : aux_sym_9112 ↪ aux_sym_491) (h1 : card I * card aux_sym_491 ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × aux_sym_491 → F) → Equiv.Perm I, (∀ (x : I × aux_sym_491 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (aux_sym_2220 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card aux_sym_9112) ∧
      aux_sym_6047 (N * q ^ 20) fun x (p : I × aux_sym_491) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × aux_sym_491)
  · refine ⟨fun _ => 1, fun x c => ?_, aux_lem_33111 aux_lem_2250 fun _ => aux_eq_lem_2840 (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty aux_sym_9112 := ⟨fun s => hE.false (aux_sym_2220 (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, aux_sym_6612⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty aux_sym_491 := ⟨aux_sym_6612⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := aux_sym_491)
  have h_step_16026 : card aux_sym_9112 ≤ card aux_sym_491 := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card aux_sym_491) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × aux_sym_491 → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have aux_sym_6589 : ∀ b : aux_sym_9112 → F, ∑ s, aux_sym_8261 (aux_sym_287 τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [aux_eq_lem_14809 hτ, aux_sym_4844, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × aux_sym_491 → F) → I × (aux_sym_491 ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => aux_sym_7789 τ (wt fun s => x (p.1, ac s)) t
  have hg1 : aux_sym_6047 (card I * (card aux_sym_491 + 300 * (card aux_sym_9112 + 1) * (τ + 1))) g1 :=
    (card_lem_107 fun p : I => aux_lem_26413 (card_eq_lem_35 (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _)
      (card_sum_eq_lem_3 (J := aux_sym_9112) (w := τ) (a := fun y s => aux_sym_287 τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => aux_lem_3365 (fun _ => aux_sym_9419.aux_sym_353 _) t)
        fun _ => aux_sym_9419.aux_sym_353 _)).mono le_rfl fun y => aux_eq_lem_4920 <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (aux_sym_4108 (h.trans (aux_sym_6589 _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = aux_sym_7789 τ (wt fun s => y (.inl (p, ac s))) from
          funext h, aux_sym_845 (hw (fun i => y (.inl i)) p), aux_sym_6589]⟩
  obtain ⟨f, finj, hf⟩ := card_sum_le_lem_26 A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (aux_sym_2220.symm i)) (finj.comp aux_sym_2220.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := aux_sym_6047.aux_decl_249 (I := I) (Kv := aux_sym_491 ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (aux_sym_6047.aux_decl_424 fun k =>
    aux_sym_6047.card_lem_14 (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (aux_sym_2220 p), ac s)) (card aux_sym_9112)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (aux_sym_2220 p) (aux_sym_2220 q) (by
          show f (aux_sym_2220.symm (aux_sym_2220 p)) < f (aux_sym_2220.symm (aux_sym_2220 q)); simpa using hpq)
        change aux_sym_8261 (aux_sym_7789 τ (wt fun s => x (σ' (g1 x) (aux_sym_2220 p), ac s))) ≤
          aux_sym_8261 (aux_sym_7789 τ (wt fun s => x (σ' (g1 x) (aux_sym_2220 q), ac s))) at this
        rwa [aux_sym_845 (hw _ _), aux_sym_845 (hw _ _)] at this) c
    rw [← (aux_sym_2220.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have aux_sym_1386 : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have h_step_17170 := Nat.mul_le_mul_right τ hR
    have e1 : card aux_sym_491 + τ ≤ card aux_sym_491 * (τ + 1) := by nlinarith
    have e2 : card aux_sym_491 + 300 * (card aux_sym_9112 + 1) * (τ + 1) ≤ card aux_sym_491 * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card aux_sym_9112 + 1 ≤ 2 * card aux_sym_491 by omega)]
    have aux_sym_7858 : card aux_sym_491 + τ + 3 * τ + τ + 4 ≤ card aux_sym_491 * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left aux_sym_1386 3)
    have aux_sym_8159 : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) aux_sym_7858), Nat.mul_le_mul h1 aux_sym_8159,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end aux_sym_4249.AuxNs385
