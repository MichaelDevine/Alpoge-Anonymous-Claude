module

public import Mathlib

@[expose] public section

namespace aux_sym_4249.AuxNs3307

variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
  [LinearOrder β]
  {x : α → L} {y : β → L}

def aux_sym_161 (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem aux_le_lem_8564 (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1)
    (h₂ : p.2 ≤ q.2) :
    aux_sym_161 x y q ≤ aux_sym_161 x y p :=
  inf_le_inf (hx h₁) (hy h₂)

omit [OrderBot L] [IsModularLattice L] in
theorem aux_eq_lem_10097 (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    aux_sym_161 x y p ⊓ aux_sym_161 x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) :=
  le_antisymm
    (le_inf (max_rec' (_ ≤ x ·) (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (max_rec' (_ ≤ y ·) (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    (le_inf (inf_le_inf (hx (le_max_left _ _)) (hy (le_max_left _ _)))
      (inf_le_inf (hx (le_max_right _ _)) (hy (le_max_right _ _))))

open Classical in
noncomputable def aux_decl_133 (a : α) (s : Finset (α × β)) : Finset (α × β) :=
  s.image fun p => (max p.1 a, p.2)

theorem le_of_finset_lem_113 (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (aux_sym_161 x y) ⊓ x a ≤ (aux_decl_133 a s).sup (aux_sym_161 x y) := by
  have hmem (p) (hp : p ∈ s) : aux_sym_161 x y (max p.1 a, p.2) ≤ (aux_decl_133 a s).sup (aux_sym_161 x y) :=
    Finset.le_sup (Finset.mem_image_of_mem _ hp)
  rcases (s.filter (·.1 < a)).eq_empty_or_nonempty with h | h
  · refine inf_le_left.trans (Finset.sup_le fun p hp => ?_)
    simpa [max_eq_left (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp))] using hmem p hp
  obtain ⟨b, hb, h_step_55500⟩ := (s.filter (·.1 < a)).exists_min_image Prod.snd h
  rw [Finset.mem_filter] at hb
  have hT : (aux_decl_133 a s).sup (aux_sym_161 x y) ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_left.trans (hx (le_max_right _ _))
  calc s.sup (aux_sym_161 x y) ⊓ x a ≤ ((aux_decl_133 a s).sup (aux_sym_161 x y) ⊔ y b.2) ⊓ x a := by
        refine inf_le_inf_right _ (Finset.sup_le fun p hp => ?_)
        rcases lt_or_ge p.1 a with hpa | hpa
        · exact le_sup_of_le_right (inf_le_right.trans (hy (h_step_55500 p (by simp [hp, hpa]))))
        · exact le_sup_of_le_left (by simpa [max_eq_left hpa] using hmem p hp)
    _ = (aux_decl_133 a s).sup (aux_sym_161 x y) ⊔ y b.2 ⊓ x a := sup_inf_assoc_of_le _ hT
    _ ≤ _ := sup_le le_rfl (by simpa [aux_sym_161, inf_comm, max_eq_right hb.2.le] using hmem b hb.1)

def finsetCardDef_62 (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n →
    (∀ p ∈ s, ∀ q ∈ t, aux_sym_161 x y p ⊓ aux_sym_161 x y q ≤ z) →
    s.sup (aux_sym_161 x y) ⊓ t.sup (aux_sym_161 x y) ≤ z

variable {z : L} {n : ℕ}

omit [LinearOrder α] [LinearOrder β] in
theorem le_of_finset_card_lem_8 (ih : finsetCardDef_62 x y z n) {s t : Finset (α × β)}
    (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, aux_sym_161 x y p ⊓ aux_sym_161 x y q ≤ z) {u v : α × β} (hu : u ∈ s) (aux_sym_6589 : v ∈ t)
    (huv : aux_sym_161 x y v ≤ aux_sym_161 x y u) : s.sup (aux_sym_161 x y) ⊓ t.sup (aux_sym_161 x y) ≤ z := by
  classical
  rw [← Finset.insert_erase aux_sym_6589, Finset.sup_insert, inf_comm,
    sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)), inf_comm]
  have := Finset.card_erase_lt_of_mem aux_sym_6589
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v aux_sym_6589))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))

theorem le_of_finset_card_lem_14 (hx : Antitone x) (hy : Antitone y) (ih : finsetCardDef_62 x y z n)
    {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, aux_sym_161 x y p ⊓ aux_sym_161 x y q ≤ z) {u v : α × β}
    (hu : u ∈ s) (aux_sym_6589 : v ∈ t) (huv : u.1 ≤ v.1) (aux_sym_2099 : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (aux_sym_161 x y) ⊓ t.sup (aux_sym_161 x y) ≤ z := by
  refine le_trans (le_inf ((le_inf inf_le_left (inf_le_right.trans (Finset.sup_le fun q hq =>
    inf_le_left.trans (hx (aux_sym_2099 q hq))))).trans (le_of_finset_lem_113 hx hy s v.1)) inf_le_right) ?_
  have hu' : (v.1, u.2) ∈ aux_decl_133 v.1 s := Finset.mem_image.2 ⟨u, hu, by simp [huv]⟩
  have hn' : (aux_decl_133 v.1 s).card + t.card ≤ n + 1 :=
    (Nat.add_le_add_right Finset.card_image_le _).trans hn
  have H' : ∀ p ∈ aux_decl_133 v.1 s, ∀ q ∈ t, aux_sym_161 x y p ⊓ aux_sym_161 x y q ≤ z := by
    intro p' hp' q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    simpa [aux_eq_lem_10097 hx hy, max_assoc, max_eq_right (aux_sym_2099 q hq)] using H p hp q hq
  rcases le_total u.2 v.2 with h | h
  · exact le_of_finset_card_lem_8 ih hn' H' hu' aux_sym_6589 (aux_le_lem_8564 hx hy le_rfl h)
  · rw [inf_comm]
    exact le_of_finset_card_lem_8 ih (by omega) (fun q hq p hp => by rw [inf_comm]; exact H' p hp q hq)
      aux_sym_6589 hu' (aux_le_lem_8564 hx hy le_rfl h)

theorem aux_lem_14626 (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : finsetCardDef_62 x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
    simp
  | succ n ih =>
    intro s t hn H
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simp
    obtain rfl | ht := t.eq_empty_or_nonempty
    · simp
    obtain ⟨u, hu, hu'⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, aux_sym_6589, hv'⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact le_of_finset_card_lem_14 hx hy ih hn H hu aux_sym_6589 h hv'
    · rw [inf_comm]
      exact le_of_finset_card_lem_14 hx hy ih (by omega) (fun q hq p hp => by rw [inf_comm]; exact H p hp q hq)
        aux_sym_6589 hu h hu'

theorem of_finset_lem_279 (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  refine le_antisymm (aux_lem_14626 hx hy _ _ s t le_rfl fun p hp q hq =>
    Finset.le_sup_of_le (Finset.mk_mem_product hp hq) (aux_eq_lem_10097 hx hy p q).le)
    (Finset.sup_le fun q hq => (aux_eq_lem_10097 hx hy q.1 q.2).ge.trans ?_)
  exact inf_le_inf (Finset.le_sup (Finset.mem_product.1 hq).1)
    (Finset.le_sup (f := aux_sym_161 x y) (Finset.mem_product.1 hq).2)

end aux_sym_4249.AuxNs3307
