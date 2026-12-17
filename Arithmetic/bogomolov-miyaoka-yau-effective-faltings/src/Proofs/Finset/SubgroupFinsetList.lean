import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

private def auxDef_12791 (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma aux_eq_lem_15449 (d k : ℕ) : (auxDef_12791 d k).val = k % (d + 2) := rfl

private def listDef_22 (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => auxDef_12791 d k

private lemma eq_of_list_lem_117 {d : ℕ} (l l' : List (Fin d)) : aux_sym_133 (l ++ l') = aux_sym_133 l * aux_sym_133 l' := by
  simp [aux_sym_133]

private lemma aux_lem_13590 {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma aux_sym_7781 (D i : ℕ) (hD : 0 < D) :
    (i + 1) % D = i % D + 1 ∨ ((i + 1) % D = 0 ∧ i % D + 1 = D) := by
  have hr := Nat.mod_lt i hD
  have hi : i + 1 = (i % D + 1) + D * (i / D) := by have := Nat.mod_add_div i D; omega
  rw [hi, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (i % D + 1) D with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h' : i % D + 1 = D := by omega
    rw [h', Nat.mod_self]
    exact ⟨rfl, rfl⟩

private lemma aux_lt_lem_332 (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma aux_eq_lem_3246 (d j : ℕ) : (listDef_22 d (j + 1)).getLast? = some (auxDef_12791 d j) := by
  simp [listDef_22, List.range_succ]

private lemma aux_lem_25100 (d n : ℕ) : aux_sym_22 (listDef_22 d n) := by
  induction n with
  | zero => simp [listDef_22, aux_sym_22]
  | succ n ih =>
    have h : listDef_22 d (n + 1) = listDef_22 d n ++ [auxDef_12791 d n] := by simp [listDef_22, List.range_succ]
    rw [aux_sym_22, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [listDef_22] at hx
    · rw [aux_eq_lem_3246] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [aux_eq_lem_15449, aux_eq_lem_15449] at this
      rcases aux_sym_7781 (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma finset_eq_lem_110 (d q : ℕ) :
    aux_sym_133 (listDef_22 d ((d + 2) * q)) = aux_sym_160 (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [listDef_22, aux_sym_133]
  | succ q ih =>
    have h : listDef_22 d ((d + 2) * (q + 1)) = listDef_22 d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, listDef_22, List.range_add, List.map_append, ← listDef_22, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, aux_eq_lem_15449]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, eq_of_list_lem_117, ih, pow_succ]
    simp [aux_sym_160]

private lemma aux_eq_lem_16014 (d j k : ℕ) (h : j < k) :
    ∃ aux_sym_5108, listDef_22 d k = listDef_22 d j ++ auxDef_12791 d j :: aux_sym_5108 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => auxDef_12791 d (j + (i + 1)), ?_⟩
  simp [listDef_22, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma aux_sym_9360 {α : Type} (f : ℕ → α) (m : List α) :
    m = (List.range m.length).map f ∨ ∃ j e m', m = (List.range j).map f ++ e :: m' ∧ e ≠ f j := by
  induction m generalizing f with
  | nil => simp
  | cons a m ih =>
    by_cases ha : a = f 0
    · rcases ih (fun i => f (i + 1)) with h | ⟨j, e, m', h, he⟩
      · left
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← ha]
        exact congrArg (a :: ·) h
      · right
        refine ⟨j + 1, e, m', ?_, he⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, List.cons_append]
        exact congrArg (a :: ·) h
    · right
      exact ⟨0, a, m, by simp, ha⟩

private lemma list_le_lem_17 {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), aux_sym_22 x → aux_sym_22 y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ aux_sym_22 (x₁ ++ y₂) ∧
      aux_sym_133 (x₁ ++ y₂) = aux_sym_133 x * aux_sym_133 y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [aux_sym_133]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : aux_sym_22 y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : aux_sym_22 x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, eq_of_list_lem_117, show a :: y = [a] ++ y from rfl, eq_of_list_lem_117]
      simp only [aux_sym_133, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), aux_lem_13590, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [eq_of_list_lem_117]⟩
      rw [aux_sym_22, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v aux_sym_6589 aux_sym_8036
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at aux_sym_6589
      subst aux_sym_6589 aux_sym_8036
      exact hl hu

private lemma aux_eq_lem_12779 {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ auxDef_12791 d j)
    (hr : ∀ a, (listDef_22 d j).getLast? = some a → e ≠ a) :
    aux_sym_302 (listDef_22 d j).getLast? (some (auxDef_12791 d j)) + aux_sym_302 (some (auxDef_12791 d j)) (some e) -
      aux_sym_302 (listDef_22 d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, aux_eq_lem_15449]))
    simp only [listDef_22, List.range_zero, List.map_nil, List.getLast?_nil, aux_sym_302, aux_eq_lem_15449, Nat.zero_mod, aux_lt_lem_332]
    split_ifs <;> omega
  · rw [aux_eq_lem_3246]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (aux_eq_lem_3246 d i) (Fin.ext (by simp [h, aux_eq_lem_15449]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, aux_eq_lem_15449]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [aux_sym_302, aux_eq_lem_15449, aux_lt_lem_332]
    rcases aux_sym_7781 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma aux_eq_lem_1837 {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    aux_sym_302 (listDef_22 d k).getLast? (some (auxDef_12791 d k)) + aux_sym_302 (some (auxDef_12791 d k)) none -
      aux_sym_302 (listDef_22 d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [aux_eq_lem_3246]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [aux_sym_302, aux_eq_lem_15449, aux_lt_lem_332]
  rcases aux_sym_7781 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem aux_lem_10175 : auxDef_12597 := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, aux_sym_6598⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, h_step_23599, hw⟩ := list_le_lem_17 p (listDef_22 d ((d + 2) * n)) (aux_lem_25100 d _) hp
  rw [← finset_eq_lem_110, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [listDef_22] at this
    omega
  have hk : x₁ = listDef_22 d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [listDef_22, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases aux_sym_9360 (fun k => auxDef_12791 d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, aux_sym_9143⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = listDef_22 d m.length at hA
    rw [aux_sym_9143] at hA
    subst hA
    have aux_sym_8910 : (listDef_22 d k).length = k := by simp [listDef_22]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [finset_eq_lem_110]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨aux_sym_5108, h_step_12352⟩ := aux_eq_lem_16014 d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = listDef_22 d k ++ auxDef_12791 d k :: (aux_sym_5108 ++ y₂) := by
        rw [hk, h_step_12352]; simp
      have aux_sym_10554 := aux_sym_6598 (listDef_22 d k) (auxDef_12791 d k :: (aux_sym_5108 ++ y₂)) [] (hsplit ▸ h_step_23599) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at aux_sym_10554
      rw [hsplit, aux_sym_10554]
      exact aux_eq_lem_1837 _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = listDef_22 d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [listDef_22] at this
      omega
    obtain ⟨aux_sym_5108, h_step_12352⟩ := aux_eq_lem_16014 d j x₁.length hj
    have hsplit : x₁ ++ y₂ = listDef_22 d j ++ auxDef_12791 d j :: (aux_sym_5108 ++ y₂) := by
      rw [hk, h_step_12352]; simp
    have hr : ∀ a, (listDef_22 d j).getLast? = some a → e ≠ a := by
      intro a ha h_step_15935
      have := (List.isChain_append.1 (hm' ▸ hm : aux_sym_22 (listDef_22 d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this h_step_15935.symm
    rw [hsplit, hm', aux_sym_6598 _ _ _ (hsplit ▸ h_step_23599) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact aux_eq_lem_12779 j e he hr

end aux_sym_5167.aux_sym_7962.Order
