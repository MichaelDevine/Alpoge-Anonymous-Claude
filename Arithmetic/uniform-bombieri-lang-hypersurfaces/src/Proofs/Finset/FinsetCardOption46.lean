module

public import Proofs.Finset.LogFinsetCard17
import Proofs.Finset.FinsetCardSum37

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
  let aux_sym_10871 := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => aux_sym_8261 fun i => c (e.symm p) (aux_sym_10871 i)
  obtain ⟨L, r, h1, h2, h3⟩ := sum_eq_lem_630 (n := n) aux_sym_10871 hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => aux_sym_8261 fun i => r (aux_sym_10871 i)) k
    have := aux_injective_lem_145 (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (aux_sym_10871.surjective.forall.2 (congrFun this))
  have h4 := of_card_lem_8 (J := Bool × Fin (n + 1)) (AuxStruct224 := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : aux_sym_5976 _ (AuxNs1204 (n := n + 1) aux_sym_10871) := aux_lem_33111 (card_sum_lem_7 (h2.mul (h4.comp h1))) h3
  refine (aux_lem_20789 h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => aux_eq_lem_4920 ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have aux_sym_6438 : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have aux_sym_6135 := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {aux_sym_8606 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma AuxNs5523.aux_decl_66 [Nonempty J] (h : AuxNs5523 Kv s aux_sym_8606 φ) (k : J → Option (Fin b) → F) :
    aux_sym_3872 Kv s (aux_sym_8606 k) (φ k) :=
  aux_sym_5976.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [aux_sym_9419.aux_sym_353 _, aux_sym_9419.const _])

lemma AuxNs5523.sorted (h : AuxNs5523 Kv s aux_sym_8606 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : aux_sym_5976 s' fun x : Bool × J × Option (Fin b) → F =>
      aux_sym_294 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    aux_sym_3872 Kv (card J * (b + 1) + (s' + s)) (fun c => aux_sym_8606 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => aux_sym_9419.aux_sym_353 _
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end aux_sym_4249.AuxNs385.aux_sym_9762
