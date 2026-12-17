module

public import Proofs.Finset.FinsetCardSum25

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : AuxNs841} {X A aux_sym_6424 : Type} [Fintype A] [Fintype aux_sym_6424] {f : X → aux_sym_7418} {f' : X → A → aux_sym_7418}
  {n : X → A → Bool → ℕ}
lemma aux_lem_25130 (h : ∀ x, AuxNs408 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : AuxNs408 D i p u m f f' n :=
  fun x => h x ()
lemma aux_lem_32308 (h : AuxNs408 D i p u m f f' n) (x : X) :
    AuxNs408 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma aux_lem_527 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : AuxNs408 D i p u m f f' n :=
  ((AuxNs408.const (f := fun _ : X => 0) (m := m) (fun _ => AuxNs6840.aux_sym_256) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma aux_lem_274 (h : AuxNs408 D i p u m f f' n) (M : X → aux_sym_7418) (he : ∀ x, AuxNs6840 0 i (M x)) (hn : ∀ x, aux_sym_2804 D (M x) ≤ 2 ^ m') :
    AuxNs408 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.aux_sym_234 (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma aux_lem_22596 (h : AuxNs408 D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    AuxNs408 D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma aux_eq_lem_5655 {f' : X → (A → F) → aux_sym_7418} {g : X → (A → F) → Bool × aux_sym_6424 → F}
    (h : AuxNs408 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    AuxNs408 D i p u m f (fun x (a : A ⊕ Bool × aux_sym_6424 → F) =>
      aux_sym_294 ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [aux_sym_10983]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (aux_sym_294 (_ = g x _))]
  exact sum_eq_lem_921 (g x a) fun b => aux_sym_294 ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma sum_prod_eq_lem_11 (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → aux_sym_7418) (f : J → V → aux_sym_7418) :
    ∑ u : J → V, G (fun j => u j) * (aux_sym_294 (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (aux_sym_7818 fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, aux_eq_lem_4920 (iff_true_intro (by grind)), aux_eq_lem_14101, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma sum_eq_lem_243 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma aux_lem_13047 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [sum_eq_lem_243, Fintype.sum_sum_type]
lemma aux_sym_3141 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [sum_eq_lem_243, Fintype.sum_prod_type]
lemma sum_eq_lem_896 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [sum_eq_lem_243]; exact sum_comm
lemma aux_lem_17237 : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma aux_sym_6537 (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (aux_sym_5284 : J → K)
def aux_decl_418 (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => aux_sym_294 (κ = aux_sym_5284 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma prod_eq_lem_52 {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, aux_sym_5284 (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (aux_sym_5284 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    aux_sym_7730 (aux_decl_418 e aux_sym_5284 y) = ∏ κ, aux_sym_7730 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, aux_decl_418 e aux_sym_5284 y (i, .inl (.inr k)) = aux_decl_418 e aux_sym_5284 y (j, .inl (.inr k))) ↔
      (∀ κ, (aux_sym_294 (κ = aux_sym_5284 i) : F) = aux_sym_294 (κ = aux_sym_5284 j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (aux_lem_10008 e (Sum.elim (fun κ => aux_sym_294 (κ = aux_sym_5284 i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => aux_sym_294 (κ = aux_sym_5284 j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine prod_eq_lem_110 _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, aux_eq_lem_14101] at this
    exact aux_sym_9302.1 this.symm
  · simp [tg, hk]
lemma aux_lem_21992 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, aux_sym_9419 (y · p)) (p) :
    aux_sym_9419 fun z => aux_decl_418 e aux_sym_5284 (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [aux_decl_418, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine aux_sym_9419.aux_lem_459 (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [aux_sym_9419.const (ι := ι) (aux_sym_294 (a = aux_sym_5284 j)), h _]
  · exact h _
end

lemma prod_lem_107 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : aux_sym_7730 (aux_decl_418 e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, aux_sym_7730 fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, aux_sym_7730 fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [prod_eq_lem_52 e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end aux_sym_4249.AuxNs385.AuxNs5553
