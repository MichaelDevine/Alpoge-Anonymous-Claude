import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private lemma core_arithmetic_lt_lem_770 (a b : Fin d) :
    matrix_linear_eq_lem_192 (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [matrix_linear_eq_lem_192]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma core_arithmetic_eq_zero_lem_208 (y : Option (Fin d)) : matrix_linear_eq_lem_192 none y = 0 := rfl

private lemma core_arithmetic_eq_zero_lem_1020 (x : Option (Fin d)) : matrix_linear_eq_lem_192 x none = 0 := by
  cases x <;> rfl

private lemma core_arithmetic_eq_lem_9728 (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (h_ne_hyp_168 : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    matrix_linear_eq_lem_192 x y + matrix_linear_eq_lem_192 y z - matrix_linear_eq_lem_192 x z = 1 ∨ matrix_linear_eq_lem_192 x y + matrix_linear_eq_lem_192 y z - matrix_linear_eq_lem_192 x z = -1 := by
  have zmodDef_48 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at h_ne_hyp_168
  · simp at hx
  · simp at hx
  · have := zmodDef_48 a b (hyz a rfl b rfl)
    simp only [core_arithmetic_eq_zero_lem_208, core_arithmetic_lt_lem_770]
    split_ifs <;> omega
  · simp at h_ne_hyp_168
  · have := zmodDef_48 c b (hxz c rfl b rfl)
    simp only [core_arithmetic_eq_zero_lem_208, core_arithmetic_eq_zero_lem_1020, core_arithmetic_lt_lem_770]
    split_ifs <;> omega
  · have := zmodDef_48 c a (hxy c rfl a rfl)
    simp only [core_arithmetic_eq_zero_lem_1020, core_arithmetic_lt_lem_770]
    split_ifs <;> omega
  · have := zmodDef_48 a b (hyz a rfl b rfl)
    have := zmodDef_48 c b (hxz c rfl b rfl)
    have := zmodDef_48 c a (hxy c rfl a rfl)
    simp only [core_arithmetic_lt_lem_770]
    split_ifs <;> omega

private lemma core_arithmetic_eq_lem_13176 (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    matrix_linear_eq_lem_192 x (some a) + matrix_linear_eq_lem_192 (some a) z - matrix_linear_eq_lem_192 x z = 1 := by
  have zmodDef_48 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := zmodDef_48 b a fun h => hza (h ▸ rfl)
    simp only [core_arithmetic_eq_zero_lem_208, core_arithmetic_lt_lem_770]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [core_arithmetic_eq_zero_lem_1020, core_arithmetic_lt_lem_770]
    split_ifs <;> omega
  · have := hxa c rfl
    have := zmodDef_48 b a fun h => hza (h ▸ rfl)
    have := zmodDef_48 c b (hxz c rfl b rfl)
    simp only [core_arithmetic_lt_lem_770]
    split_ifs <;> omega

private lemma core_arithmetic_ne_lem_70 : abs_sum_exists_of_deg_lem ([] : List (Fin d)) = 1 := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_ne_lem_60 {u v : List (Fin d)} (h : PolynomialRingsNs6 (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma core_arithmetic_eq_lem_9340 (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma core_arithmetic_eq_lem_13476 (n : ℕ) : PolynomialRingsNs6 (List.finRange n) :=
  (core_arithmetic_eq_lem_9340 n).imp fun a b h hab => by subst hab; omega

private lemma core_arithmetic_eq_lem_20198 (n : ℕ) : coreArithmeticDef_36 (d := n) Finset.univ = abs_sum_exists_of_deg_lem (List.finRange n) := by
  simp [coreArithmeticDef_36]

private lemma core_arithmetic_eq_lem_18760 (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma core_arithmetic_eq_lem_11780 (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem core_arithmetic_eq_lem_6494 : IsCoreArithmeticEqPred1644 := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, h_step_hyp_45610⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [h_step_hyp_45610 u v w hl hl' hvw]
    refine core_arithmetic_eq_lem_9728 _ _ _ (core_arithmetic_ne_lem_60 hl)
      (core_arithmetic_ne_lem_60 hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases core_arithmetic_eq_lem_15176 : v = []
      · subst core_arithmetic_eq_lem_15176
        exact hg (by simp [core_arithmetic_ne_lem_70])
      · exact hh (by simp [hcon core_arithmetic_eq_lem_15176, core_arithmetic_ne_lem_70])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [core_arithmetic_eq_lem_20198] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have h_step_hyp_26672 := core_arithmetic_eq_lem_13476 (d + 2)
    rw [huv] at h_step_hyp_26672 hgd ⊢
    rw [h_step_hyp_45610 u v w h_step_hyp_26672 hl hvw]
    have hsucc := core_arithmetic_eq_lem_9340 (d + 2)
    rw [huv] at hsucc
    have h_le_hyp_13632 := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, core_arithmetic_eq_lem_18760]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := core_arithmetic_ne_lem_60 hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, core_arithmetic_eq_zero_lem_208, core_arithmetic_eq_zero_lem_1020, core_arithmetic_lt_lem_770,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine core_arithmetic_eq_lem_13176 _ _ a (fun c hc => h_le_hyp_13632 c hc a rfl) ?_ (hvw a rfl)
        (core_arithmetic_ne_lem_60 hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := core_arithmetic_eq_lem_11780 (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [core_arithmetic_ne_lem_70])

end Arithmetic2.MilnorWood.Order
