import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ}

private lemma aux_lt_lem_1137 (a b : Fin d) :
    aux_sym_302 (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [aux_sym_302]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma eq_zero_of_option_lem_3 (y : Option (Fin d)) : aux_sym_302 none y = 0 := rfl

private lemma eq_zero_of_option_lem_10 (x : Option (Fin d)) : aux_sym_302 x none = 0 := by
  cases x <;> rfl

private lemma eq_of_option_lem_28 (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (h_step_21101 : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    aux_sym_302 x y + aux_sym_302 y z - aux_sym_302 x z = 1 ∨ aux_sym_302 x y + aux_sym_302 y z - aux_sym_302 x z = -1 := by
  have aux_sym_1515 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at h_step_21101
  · simp at hx
  · simp at hx
  · have := aux_sym_1515 a b (hyz a rfl b rfl)
    simp only [eq_zero_of_option_lem_3, aux_lt_lem_1137]
    split_ifs <;> omega
  · simp at h_step_21101
  · have := aux_sym_1515 c b (hxz c rfl b rfl)
    simp only [eq_zero_of_option_lem_3, eq_zero_of_option_lem_10, aux_lt_lem_1137]
    split_ifs <;> omega
  · have := aux_sym_1515 c a (hxy c rfl a rfl)
    simp only [eq_zero_of_option_lem_10, aux_lt_lem_1137]
    split_ifs <;> omega
  · have := aux_sym_1515 a b (hyz a rfl b rfl)
    have := aux_sym_1515 c b (hxz c rfl b rfl)
    have := aux_sym_1515 c a (hxy c rfl a rfl)
    simp only [aux_lt_lem_1137]
    split_ifs <;> omega

private lemma eq_of_option_lem_45 (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    aux_sym_302 x (some a) + aux_sym_302 (some a) z - aux_sym_302 x z = 1 := by
  have aux_sym_1515 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := aux_sym_1515 b a fun h => hza (h ▸ rfl)
    simp only [eq_zero_of_option_lem_3, aux_lt_lem_1137]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [eq_zero_of_option_lem_10, aux_lt_lem_1137]
    split_ifs <;> omega
  · have := hxa c rfl
    have := aux_sym_1515 b a fun h => hza (h ▸ rfl)
    have := aux_sym_1515 c b (hxz c rfl b rfl)
    simp only [aux_lt_lem_1137]
    split_ifs <;> omega

private lemma list_eq_lem_9 : aux_sym_133 ([] : List (Fin d)) = 1 := by
  simp [aux_sym_133]

private lemma ne_of_list_lem {u v : List (Fin d)} (h : aux_sym_22 (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma list_eq_lem_13 (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma list_lem_10 (n : ℕ) : aux_sym_22 (List.finRange n) :=
  (list_eq_lem_13 n).imp fun a b h hab => by subst hab; omega

private lemma finset_list_eq_lem_8 (n : ℕ) : aux_sym_160 (d := n) Finset.univ = aux_sym_133 (List.finRange n) := by
  simp [aux_sym_160]

private lemma list_eq_lem_36 (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma list_eq_lem_17 (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem aux_lem_8411 : auxDef_7675 := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, h_step_40263⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [h_step_40263 u v w hl hl' hvw]
    refine eq_of_option_lem_28 _ _ _ (ne_of_list_lem hl)
      (ne_of_list_lem hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases aux_sym_6589 : v = []
      · subst aux_sym_6589
        exact hg (by simp [list_eq_lem_9])
      · exact hh (by simp [hcon aux_sym_6589, list_eq_lem_9])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [finset_list_eq_lem_8] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have h_step_23599 := list_lem_10 (d + 2)
    rw [huv] at h_step_23599 hgd ⊢
    rw [h_step_40263 u v w h_step_23599 hl hvw]
    have hsucc := list_eq_lem_13 (d + 2)
    rw [huv] at hsucc
    have h_step_49348 := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, list_eq_lem_36]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := ne_of_list_lem hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, eq_zero_of_option_lem_3, eq_zero_of_option_lem_10, aux_lt_lem_1137,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine eq_of_option_lem_45 _ _ a (fun c hc => h_step_49348 c hc a rfl) ?_ (hvw a rfl)
        (ne_of_list_lem hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := list_eq_lem_17 (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [list_eq_lem_9])

end aux_sym_5167.aux_sym_7962.Order
