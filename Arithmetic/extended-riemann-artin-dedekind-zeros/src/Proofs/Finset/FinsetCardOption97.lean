module
public import Proofs.Finset.LogFinsetCard17
import Proofs.Finset.FinsetCardSum78

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_9762
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J : Type} [Fintype J] {n : ℕ}

def AuxNs2657 {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma aux_lem_6369 {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, AuxNs2657 e fun s => c (σ c s)) ∧
      aux_sym_5976 (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        aux_sym_294 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  classical
  let aux_sym_10871 : Fin (card C) → C := (Fintype.equivFin C).symm
  let key : (J → C → F) → Fin (n + 1) → ℕ := fun c q => aux_sym_8261 fun i => c (e.symm q) (aux_sym_10871 i)
  refine ⟨fun c => (e.trans (Tuple.sort (key c))).trans e.symm, fun c => ?_, ?_⟩
  · intro s s' s'' h1 h2 h3
    simp only [Equiv.trans_apply] at h3 ⊢
    have hm := Tuple.monotone_sort (key c)
    have a1 := hm h1
    have a2 := hm h2
    simp only [Function.comp_apply] at a1 a2
    have a3 : key c (Tuple.sort (key c) (e s)) = key c (Tuple.sort (key c) (e s'')) := by
      simp only [key, h3]
    have aux_sym_6438 : key c (Tuple.sort (key c) (e s')) = key c (Tuple.sort (key c) (e s)) := by
      have aux_sym_8407 : key c (Tuple.sort (key c) (e s)) ≤ key c (Tuple.sort (key c) (e s')) := a1
      have aux_sym_6691 : key c (Tuple.sort (key c) (e s')) ≤ key c (Tuple.sort (key c) (e s'')) := a2
      omega
    have := aux_injective_lem_145 aux_sym_6438
    funext t
    simpa [aux_sym_10871] using congrFun this (Fintype.equivFin C t)
  · obtain ⟨L, r, hr, hL, hS⟩ := sum_eq_lem_630 (τ := T) aux_sym_10871 hn
    have hP := of_card_lem_8 (J := Bool × Fin (n + 1)) (AuxStruct224 := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1)
      (b := 8 * (T + 1)) (by simp) (by rw [pow_succ]; omega) (by simp; omega)
    have h1 := aux_lem_20789 (card_sum_lem_7 (B := Fin (n + 1) × Fin T) (aux_sym_5976.mul hL (aux_sym_5976.comp hP hr)))
      fun q : Bool × Fin (n + 1) × C => (q.1, e.symm q.2.1, q.2.2)
    refine aux_sym_5976.mono h1 ?_ fun x => ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left n hC
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (n * T * T), Nat.zero_le (n * T * T * T), Nat.zero_le (T * T * T)]
    · rw [← hS]
      unfold AuxNs1204
      congr 1
      apply propext
      constructor
      · intro H s t
        simpa using H (e s) t
      · intro H p t
        simpa using H (e.symm p) t

variable {J' Kv : Type} {b s s' : ℕ} {aux_sym_8606 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma AuxNs5523.aux_decl_66 [Nonempty J] (h : AuxNs5523 Kv s aux_sym_8606 φ) (k : J → Option (Fin b) → F) :
    aux_sym_3872 Kv s (aux_sym_8606 k) (φ k) := by
  obtain ⟨i⟩ : Nonempty ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv)) := ⟨(.inl (Classical.arbitrary J), .inl none)⟩
  unfold AuxNs5523 at h
  refine aux_sym_5976.mono (aux_sym_5976.comp h (g := fun x => Sum.elim x fun q => k q.1 q.2) ?_) le_rfl fun x => rfl
  rintro (j | q)
  · exact ⟨j, id, fun x => rfl⟩
  · exact ⟨i, fun _ => k q.1 q.2, fun x => rfl⟩

lemma AuxNs5523.sorted (h : AuxNs5523 Kv s aux_sym_8606 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : aux_sym_5976 s' fun x : Bool × J × Option (Fin b) → F =>
      aux_sym_294 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    aux_sym_3872 Kv (card J * (b + 1) + (s' + s)) (fun c => aux_sym_8606 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  classical
  unfold AuxNs5523 at h
  unfold aux_sym_3872
  have h1 : aux_sym_5976 s' fun y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
      aux_sym_294 (∀ s t, y (.inr (s, t)) = y (.inl (.inl (σ (fun a t => y (.inl (.inl a, .inl t))) s), .inl t))) :=
    aux_lem_20789 h' (fun
      | (true, s, t) => .inr (s, t)
      | (false, a, t) => .inl (.inl a, .inl t) :
      Bool × J × Option (Fin b) → (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b))
  have e : Fintype.card (J × Option (Fin b)) = card J * (b + 1) := by simp
  rw [← e]
  refine card_lem_40 (aux_lem_26413 h1 h)
    (fun x q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2)) fun x aux_sym_1749 => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨H1, H2⟩
    obtain rfl : aux_sym_1749 = fun q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2) :=
      funext fun q => H1 q.1 q.2
    exact ⟨rfl, H2⟩
  · rintro ⟨rfl, H2⟩
    exact ⟨fun _ _ => rfl, H2⟩

end
end aux_sym_4249.AuxNs385.aux_sym_9762
