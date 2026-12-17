module

public import Proofs.Finset.FinsetCardSum72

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
variable {D i u m m' : ℕ} {p : AuxNs841} {X A aux_sym_6424 : Type} [Fintype A] [Fintype aux_sym_6424] {f : X → aux_sym_7418}
  {f' : X → A → aux_sym_7418} {n : X → A → Bool → ℕ}
lemma aux_lem_25130 (h : ∀ x, AuxNs408 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    AuxNs408 D i p u m f f' n :=
  fun x => h x ()
lemma aux_lem_32308 (h : AuxNs408 D i p u m f f' n) (x : X) :
    AuxNs408 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma aux_lem_527 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : AuxNs408 D i p u m f f' n :=
  ((AuxNs408.const (f := fun _ : X => (0 : aux_sym_7418)) (m := 0) (fun _ => AuxNs6840.aux_sym_256) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma aux_lem_274 (h : AuxNs408 D i p u m f f' n) (M : X → aux_sym_7418) (he : ∀ x, AuxNs6840 0 i (M x))
    (hn : ∀ x, aux_sym_2804 D (M x) ≤ 2 ^ m') :
    AuxNs408 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.aux_sym_234 (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma aux_lem_22596 (h : AuxNs408 D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    AuxNs408 D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma aux_eq_lem_5655 {f' : X → (A → F) → aux_sym_7418} {g : X → (A → F) → Bool × aux_sym_6424 → F}
    (h : AuxNs408 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    AuxNs408 D i p u m f (fun x (a : A ⊕ Bool × aux_sym_6424 → F) =>
      aux_sym_294 ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [aux_sym_10983]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma sum_prod_eq_lem_11 (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → aux_sym_7418) (f : J → V → aux_sym_7418) :
    ∑ u : J → V, G (fun j => u j) * (aux_sym_294 (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [aux_sym_7818, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [aux_eq_lem_2840 fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma sum_eq_lem_243 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma aux_lem_13047 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [sum_eq_lem_243, Fintype.sum_sum_type]
lemma aux_sym_3141 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [sum_eq_lem_243, Fintype.sum_prod_type]
lemma sum_eq_lem_896 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [sum_eq_lem_243]
  exact sum_comm
lemma aux_lem_17237 : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma aux_sym_6537 (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (aux_sym_5284 : J → K)
def aux_decl_418 (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => aux_sym_294 (κ = aux_sym_5284 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma prod_eq_lem_52 {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, aux_sym_5284 (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (aux_sym_5284 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    aux_sym_7730 (aux_decl_418 e aux_sym_5284 y) = ∏ κ, aux_sym_7730 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine prod_eq_lem_110 (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨aux_sym_5284 j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [aux_decl_418, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact aux_sym_9302.1 (q.symm.trans (aux_eq_lem_2840 trivial))
  · simp only [aux_decl_418, Sum.elim_inl, Sum.elim_inr]
    rw [aux_lem_10008]
    simp [Sum.forall, hk]
lemma aux_lem_21992 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, aux_sym_9419 (y · p)) (p) :
    aux_sym_9419 fun z => aux_decl_418 e aux_sym_5284 (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [aux_decl_418, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [aux_sym_9419.const _, h (j, .inl (.inr t))]
    · simp only [aux_decl_418, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact aux_sym_9419.const _
  · exact h (j, .inr v)
end

lemma prod_lem_107 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    aux_sym_7730 (aux_decl_418 e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, aux_sym_7730 fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, aux_sym_7730 fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (prod_eq_lem_52 e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end aux_sym_4249.AuxNs385.AuxNs5553
