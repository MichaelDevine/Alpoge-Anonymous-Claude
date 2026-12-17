module

public import Proofs.Finset.FinsetCardOption40
import Proofs.Finset.FinsetCardSum37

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

lemma card_sum_le_lem_26 (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma aux_sym_6047.aux_decl_249 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (aux_sym_10871 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → aux_sym_8261 (fun b => x (σ x p, aux_sym_10871 b)) ≤ aux_sym_8261 fun b => x (σ x q, aux_sym_10871 b)) ∧
    aux_sym_6047 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := sum_eq_lem_630 (τ := τ) aux_sym_10871 (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b)) (o.symm.strictMono l).le, ?_⟩
  have hp := of_card_lem_8 (J := Bool × Fin (n + 1)) (AuxStruct224 := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_lem_20789 h2 ρ).mul (hp.comp fun i => (h1 i).aux_sym_9758 ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (aux_eq_lem_4920 ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma aux_sym_6047.aux_sym_3944 {A C I aux_sym_491 aux_sym_9112 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype aux_sym_491] [Fintype aux_sym_9112] {N q τ : ℕ}
    (aux_sym_2220 : A × C ≃ I) (ac : aux_sym_9112 ↪ aux_sym_491) (h1 : card I * card aux_sym_491 ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × aux_sym_491 → F) → Equiv.Perm I, (∀ (x : I × aux_sym_491 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (aux_sym_2220 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card aux_sym_9112) ∧
      aux_sym_6047 (N * q ^ 20) fun x (p : I × aux_sym_491) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × aux_sym_491) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, aux_lem_33111 aux_lem_2250 fun x => aux_eq_lem_2840 (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (aux_sym_2220 (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty aux_sym_491 := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card aux_sym_491 ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card aux_sym_9112 ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := card_sum_le_lem_26 A C
  obtain ⟨σ, s1, s2⟩ := @aux_sym_6047.aux_decl_249 I (aux_sym_491 ⊕ Fin τ) _ (.lift' _ (f1.comp aux_sym_2220.symm.injective)) _ _ _ τ τ .inr (by omega)
  have aux_sym_4640 : ∀ a : aux_sym_9112 → F, aux_sym_8261 (aux_sym_7789 τ (wt a)) = wt a := fun a => aux_sym_845 ((card_le_univ _).trans_lt (by omega))
  let aux_sym_3555 := fun (x : I × aux_sym_491 → F) (p : I × (aux_sym_491 ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (aux_sym_7789 τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : aux_sym_6047 (card I * (card aux_sym_491 + 300 * (card aux_sym_9112 + 1) * (τ + 1))) aux_sym_3555 := by
    refine aux_lem_33111 (card_lem_107 fun p : I => aux_lem_26413
      (card_eq_lem_35 (fun k => .aux_sym_353 (.inr (p, .inl k))) fun k => .aux_sym_353 (.inl (p, k)))
      (card_sum_eq_lem_3 (a := fun (x : _ ⊕ _ → F) s => aux_sym_287 τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => aux_lem_3365 fun _ => .aux_sym_353 _) fun t => .aux_sym_353 (.inr (p, .inr t)))) fun x => aux_eq_lem_4920 ?_
    have : ∀ a : aux_sym_9112 → F, ∑ s, aux_sym_8261 (aux_sym_287 τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [aux_eq_lem_14809 hτ]; rcases aux_sym_5877 (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, aux_sym_3555, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg aux_sym_8261 (funext h)).trans (aux_sym_4640 _), fun h => congrFun (aux_sym_4108 h)⟩
  refine ⟨fun x => σ (aux_sym_3555 x), fun x c => ?_, ((g1.comp s2).comp (aux_sym_6047.aux_decl_424 fun p : I × aux_sym_491 =>
    aux_sym_6047.card_lem_14 (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (aux_sym_3555 x) (aux_sym_2220 p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← aux_sym_4640, ← aux_sym_4640 fun s => x (σ _ (aux_sym_2220 q), ac s)]
      exact s1 (aux_sym_3555 x) (aux_sym_2220 p) (aux_sym_2220 q) (by change f (aux_sym_2220.symm (aux_sym_2220 p)) < f (aux_sym_2220.symm (aux_sym_2220 q)); simpa using o)
    · exact congrArg (· + _) ((aux_sym_2220.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card aux_sym_491 + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card aux_sym_491 + 300 * (card aux_sym_9112 + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card aux_sym_491 + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end aux_sym_4249.AuxNs385
