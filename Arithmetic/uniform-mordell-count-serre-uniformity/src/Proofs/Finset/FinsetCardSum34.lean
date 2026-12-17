module

public import Proofs.Topology.ZmodFilterLog

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

def finsetSumDef_59 {l : ℕ} (L : Finset (Fin l)) (s : zmodDef l) : zmodDef l := ∑ i ∈ L, Pi.single i (s i)

lemma aux_eq_lem_14556 {l : ℕ} (s : zmodDef l) : finsetSumDef_59 univ s = s := univ_sum_single s

lemma card_eq_of_finset_lem_9 {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → zmodDef l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → zmodDef l} {u : (ι → F) → zmodDef l × Q → F} {v : (ι → F) → K → F},
      (∀ i, aux_sym_9419 (s · i)) → (∀ p, aux_sym_9419 (u · p)) → (∀ k, aux_sym_9419 (v · k)) →
      aux_sym_5976 (129 * #L * card (zmodDef l × Q) + card K) fun x =>
        aux_sym_294 (∀ k, v x k = u x ((r k).1 + finsetSumDef_59 L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu aux_sym_6589
    refine (card_lem_107 fun k => aux_sym_8141 (aux_sym_6589 k) (hu (r k)) (aux_sym_6589 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [finsetSumDef_59]
  | insert i L hi ih =>
    intro ι s u v hs hu aux_sym_6589
    have aux_sym_8131 : aux_sym_5976 (card (zmodDef l × Q) * 128) fun x : ι ⊕ zmodDef l × Q → F => aux_sym_294 (∀ p : zmodDef l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine aux_lem_33111 (card_lem_107 fun p : zmodDef l × Q => aux_lem_27554 (.aux_sym_353 (.inr p)) ((hs i).aux_sym_9758 .inl) ((hu p).aux_sym_9758 .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).aux_sym_9758 .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases aux_sym_5877 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have aux_sym_5108 := ih (ι := ι ⊕ zmodDef l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).aux_sym_9758 .inl) (fun _ => .aux_sym_353 _)
      fun k => (aux_sym_6589 k).aux_sym_9758 .inl
    refine aux_lem_18852 (card_lem_40 (aux_lem_26413 aux_sym_8131 aux_sym_5108) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, finsetSumDef_59, sum_insert hi, add_comm (Pi.single i (s x i) : zmodDef l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma card_eq_lem_161 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → zmodDef l × Q) {s : (ι → F) → zmodDef l}
    {u : (ι → F) → zmodDef l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, aux_sym_9419 (s · i)) (hu : ∀ p, aux_sym_9419 (u · p))
    (aux_sym_6589 : ∀ k, aux_sym_9419 (v · k)) :
    aux_sym_5976 (129 * l * card (zmodDef l × Q) + card K) fun x => aux_sym_294 (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [aux_eq_lem_14556, card_univ, Fintype.card_fin] using card_eq_of_finset_lem_9 r univ hs hu aux_sym_6589

lemma card_eq_lem_167 {l T : ℕ} (τ : zmodDef l → zmodDef T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → zmodDef l × Q) :
    AuxNs5964 (card (zmodDef l × Q) + ((129 * l * card (zmodDef l × Q) + card (zmodDef l × Q)) +
      (129 * l * card (zmodDef l × Q) + card K))) fun z : zmodDef T → Fin l ⊕ zmodDef l × Q ⊕ K → F =>
      aux_sym_294 (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have h_step_7872 := card_eq_lem_161 (ι := zmodDef T × ((Fin l ⊕ zmodDef l × Q ⊕ K) ⊕ zmodDef l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _
  have h_step_33181 := card_eq_lem_161 (ι := zmodDef T × ((Fin l ⊕ zmodDef l × Q ⊕ K) ⊕ zmodDef l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _
  refine aux_lem_11290 (sum_lem_71 (aux_lem_20457 (aux_lem_26413 h_step_7872 h_step_33181))) le_rfl fun z => ?_
  simp only [prod_eq_lem_128, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (AuxNs385.ZmodFinsetNs5.sum_eq_lem_914 (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem card_eq_lem_139 {T' l T : ℕ} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Q : Type) [Fintype Q] (S : zmodDef l → Prop) :
    auxDef_2463 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zmodDef T → zmodDef l × Q ⊕ Q × {j // S j} → F =>
      aux_sym_294 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (zmodDef l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    aux_lem_11290 (card_eq_lem_167 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => aux_eq_lem_4920 ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (zmodDef l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (zmodDef l × Q))]
  have two : ∀ a b : zmodDef l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have aux_sym_4175 : ∀ a b : zmodDef l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, aux_sym_4175, Subtype.forall]

end
end aux_sym_4249.AuxNs385
