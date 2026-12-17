module
public import Proofs.Topology.ZmodFilterLog5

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

private lemma aux_lem_23607 {ι B : Type} {f : (ι → F) → F} (h : aux_sym_9419 f) : aux_sym_9419 fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma aux_lem_20647 {ι : Type} (i : ι) : aux_sym_9419 fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma card_eq_of_finset_lem_9 {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → zmodDef l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → zmodDef l} {u : (ι → F) → zmodDef l × Q → F} {v : (ι → F) → K → F},
      (∀ i, aux_sym_9419 (s · i)) → (∀ p, aux_sym_9419 (u · p)) → (∀ k, aux_sym_9419 (v · k)) →
      aux_sym_5976 (129 * #L * card (zmodDef l × Q) + card K) fun x =>
        aux_sym_294 (∀ k, v x k = u x ((r k).1 + finsetSumDef_59 L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu aux_sym_6589
    refine (card_lem_107 fun k => aux_sym_8141 (aux_sym_6589 k) (hu (r k)) (aux_sym_6589 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [finsetSumDef_59]
  | @insert i L hi ih =>
    intro ι s u v hs hu aux_sym_6589
    have aux_sym_10417 : aux_sym_5976 (card (zmodDef l × Q) * 128) fun y : ι ⊕ (zmodDef l × Q) → F =>
        aux_sym_294 (∀ p : zmodDef l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      card_lem_107 fun p => aux_lem_27554 (aux_lem_20647 (Sum.inr p : ι ⊕ (zmodDef l × Q))) (aux_lem_23607 (hs i)) (aux_lem_23607 (hu p)) (aux_lem_23607 (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := aux_lem_26413 aux_sym_10417 (ih (ι := ι ⊕ (zmodDef l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => aux_lem_23607 (hs j))
      (fun p => aux_lem_20647 (Sum.inr p : ι ⊕ (zmodDef l × Q))) (fun k => aux_lem_23607 (aux_sym_6589 k)))
    refine aux_lem_18852 (card_lem_40 (q := fun x => ∀ k, v x k = u x ((r k).1 + finsetSumDef_59 (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : finsetSumDef_59 (insert i L) (s x) = finsetSumDef_59 L (s x) + Pi.single i (s x i) := by
        rw [finsetSumDef_59, finsetSumDef_59, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases aux_sym_5877 (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases aux_sym_5877 (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma card_eq_lem_161 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → zmodDef l × Q) {s : (ι → F) → zmodDef l}
    {u : (ι → F) → zmodDef l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, aux_sym_9419 (s · i)) (hu : ∀ p, aux_sym_9419 (u · p))
    (aux_sym_6589 : ∀ k, aux_sym_9419 (v · k)) :
    aux_sym_5976 (129 * l * card (zmodDef l × Q) + card K) fun x => aux_sym_294 (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [finsetSumDef_59, Finset.univ_sum_single] using card_eq_of_finset_lem_9 r Finset.univ hs hu aux_sym_6589

lemma card_eq_lem_167 {l T : ℕ} (τ : zmodDef l → zmodDef T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → zmodDef l × Q) :
    AuxNs5964 (card (zmodDef l × Q) + ((129 * l * card (zmodDef l × Q) + card (zmodDef l × Q)) +
      (129 * l * card (zmodDef l × Q) + card K))) fun z : zmodDef T → Fin l ⊕ zmodDef l × Q ⊕ K → F =>
      aux_sym_294 (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := card_eq_lem_161 (ι := zmodDef T × ((Fin l ⊕ zmodDef l × Q ⊕ K) ⊕ zmodDef l × Q)) (K := zmodDef l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => aux_lem_20647 _) (fun _ => aux_lem_20647 _) (fun _ => aux_lem_20647 _)
  have h2 := card_eq_lem_161 (ι := zmodDef T × ((Fin l ⊕ zmodDef l × Q ⊕ K) ⊕ zmodDef l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => aux_lem_20647 _) (fun _ => aux_lem_20647 _) (fun _ => aux_lem_20647 _)
  refine aux_lem_11290 (sum_lem_71 (B := zmodDef l × Q) (aux_lem_20457 (T := T) (aux_lem_26413 h1 h2))) le_rfl fun z => ?_
  simp only [← prod_eq_lem_133]
  symm
  refine ZmodFinsetNs5.sum_eq_lem_914 (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem card_eq_lem_139 {T' l T : ℕ} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Q : Type) [Fintype Q] (S : zmodDef l → Prop) :
    auxDef_2463 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zmodDef T → zmodDef l × Q ⊕ Q × {j // S j} → F =>
      aux_sym_294 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : zmodDef l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : zmodDef l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := card_eq_lem_167 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, aux_lem_11290 h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (zmodDef l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show aux_sym_294 _ = aux_sym_294 _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end aux_sym_4249.AuxNs385
