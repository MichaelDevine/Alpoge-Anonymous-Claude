import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

private def coreArithmeticDef_2622 (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma core_arithmetic_eq_lem_23954 (d k : ℕ) : (coreArithmeticDef_2622 d k).val = k % (d + 2) := rfl

private def coreArithmeticDef_626 (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => coreArithmeticDef_2622 d k

private lemma core_arithmetic_eq_lem_20256 {d : ℕ} (l l' : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ l') = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem l' := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_exists_lem_568 {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma core_arithmetic_eq_zero_lem_736 (D i : ℕ) (hD : 0 < D) :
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

private lemma core_arithmetic_lt_lem_202 (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma core_arithmetic_eq_lem_4818 (d j : ℕ) : (coreArithmeticDef_626 d (j + 1)).getLast? = some (coreArithmeticDef_2622 d j) := by
  simp [coreArithmeticDef_626, List.range_succ]

private lemma abs_eq_lem_1168 (d n : ℕ) : PolynomialRingsNs6 (coreArithmeticDef_626 d n) := by
  induction n with
  | zero => simp [coreArithmeticDef_626, PolynomialRingsNs6]
  | succ n ih =>
    have h : coreArithmeticDef_626 d (n + 1) = coreArithmeticDef_626 d n ++ [coreArithmeticDef_2622 d n] := by simp [coreArithmeticDef_626, List.range_succ]
    rw [PolynomialRingsNs6, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [coreArithmeticDef_626] at hx
    · rw [core_arithmetic_eq_lem_4818] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [core_arithmetic_eq_lem_23954, core_arithmetic_eq_lem_23954] at this
      rcases core_arithmetic_eq_zero_lem_736 (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma core_arithmetic_eq_lem_16312 (d q : ℕ) :
    abs_sum_exists_of_deg_lem (coreArithmeticDef_626 d ((d + 2) * q)) = coreArithmeticDef_36 (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [coreArithmeticDef_626, abs_sum_exists_of_deg_lem]
  | succ q ih =>
    have h : coreArithmeticDef_626 d ((d + 2) * (q + 1)) = coreArithmeticDef_626 d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, coreArithmeticDef_626, List.range_add, List.map_append, ← coreArithmeticDef_626, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, core_arithmetic_eq_lem_23954]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, core_arithmetic_eq_lem_20256, ih, pow_succ]
    simp [coreArithmeticDef_36]

private lemma core_arithmetic_prop_lem_3796 (d j k : ℕ) (h : j < k) :
    ∃ IsCombinatoricsGraphLtPred14, coreArithmeticDef_626 d k = coreArithmeticDef_626 d j ++ coreArithmeticDef_2622 d j :: IsCombinatoricsGraphLtPred14 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => coreArithmeticDef_2622 d (j + (i + 1)), ?_⟩
  simp [coreArithmeticDef_626, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma core_arithmetic_ne_lem_198 {α : Type} (f : ℕ → α) (m : List α) :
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

private lemma core_arithmetic_exists_lem_1280 {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), PolynomialRingsNs6 x → PolynomialRingsNs6 y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ PolynomialRingsNs6 (x₁ ++ y₂) ∧
      abs_sum_exists_of_deg_lem (x₁ ++ y₂) = abs_sum_exists_of_deg_lem x * abs_sum_exists_of_deg_lem y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [abs_sum_exists_of_deg_lem]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : PolynomialRingsNs6 y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : PolynomialRingsNs6 x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, core_arithmetic_eq_lem_20256, show a :: y = [a] ++ y from rfl, core_arithmetic_eq_lem_20256]
      simp only [abs_sum_exists_of_deg_lem, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), core_arithmetic_exists_lem_568, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [core_arithmetic_eq_lem_20256]⟩
      rw [PolynomialRingsNs6, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at core_arithmetic_eq_lem_15176
      subst core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
      exact hl hu

private lemma core_arithmetic_eq_lem_19808 {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ coreArithmeticDef_2622 d j)
    (hr : ∀ a, (coreArithmeticDef_626 d j).getLast? = some a → e ≠ a) :
    matrix_linear_eq_lem_192 (coreArithmeticDef_626 d j).getLast? (some (coreArithmeticDef_2622 d j)) + matrix_linear_eq_lem_192 (some (coreArithmeticDef_2622 d j)) (some e) -
      matrix_linear_eq_lem_192 (coreArithmeticDef_626 d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, core_arithmetic_eq_lem_23954]))
    simp only [coreArithmeticDef_626, List.range_zero, List.map_nil, List.getLast?_nil, matrix_linear_eq_lem_192, core_arithmetic_eq_lem_23954, Nat.zero_mod, core_arithmetic_lt_lem_202]
    split_ifs <;> omega
  · rw [core_arithmetic_eq_lem_4818]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (core_arithmetic_eq_lem_4818 d i) (Fin.ext (by simp [h, core_arithmetic_eq_lem_23954]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, core_arithmetic_eq_lem_23954]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [matrix_linear_eq_lem_192, core_arithmetic_eq_lem_23954, core_arithmetic_lt_lem_202]
    rcases core_arithmetic_eq_zero_lem_736 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma core_arithmetic_eq_lem_2642 {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    matrix_linear_eq_lem_192 (coreArithmeticDef_626 d k).getLast? (some (coreArithmeticDef_2622 d k)) + matrix_linear_eq_lem_192 (some (coreArithmeticDef_2622 d k)) none -
      matrix_linear_eq_lem_192 (coreArithmeticDef_626 d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [core_arithmetic_eq_lem_4818]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [matrix_linear_eq_lem_192, core_arithmetic_eq_lem_23954, core_arithmetic_lt_lem_202]
  rcases core_arithmetic_eq_zero_lem_736 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem core_arithmetic_eq_lem_7920 : IsCoreArithmeticEqPred2718 := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, matrix_eq_of_mvpoly_poly_lem_14⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, h_step_hyp_26672, hw⟩ := core_arithmetic_exists_lem_1280 p (coreArithmeticDef_626 d ((d + 2) * n)) (abs_eq_lem_1168 d _) hp
  rw [← core_arithmetic_eq_lem_16312, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [coreArithmeticDef_626] at this
    omega
  have hk : x₁ = coreArithmeticDef_626 d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [coreArithmeticDef_626, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases core_arithmetic_ne_lem_198 (fun k => coreArithmeticDef_2622 d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, artin_galois_eq_lem_8704⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = coreArithmeticDef_626 d m.length at hA
    rw [artin_galois_eq_lem_8704] at hA
    subst hA
    have artin_galois_exists_lem_838 : (coreArithmeticDef_626 d k).length = k := by simp [coreArithmeticDef_626]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [core_arithmetic_eq_lem_16312]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨IsCombinatoricsGraphLtPred14, h_prod_mem_hyp_4⟩ := core_arithmetic_prop_lem_3796 d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = coreArithmeticDef_626 d k ++ coreArithmeticDef_2622 d k :: (IsCombinatoricsGraphLtPred14 ++ y₂) := by
        rw [hk, h_prod_mem_hyp_4]; simp
      have artin_galois_eq_of_mvpoly_poly_lem_392 := matrix_eq_of_mvpoly_poly_lem_14 (coreArithmeticDef_626 d k) (coreArithmeticDef_2622 d k :: (IsCombinatoricsGraphLtPred14 ++ y₂)) [] (hsplit ▸ h_step_hyp_26672) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at artin_galois_eq_of_mvpoly_poly_lem_392
      rw [hsplit, artin_galois_eq_of_mvpoly_poly_lem_392]
      exact core_arithmetic_eq_lem_2642 _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = coreArithmeticDef_626 d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [coreArithmeticDef_626] at this
      omega
    obtain ⟨IsCombinatoricsGraphLtPred14, h_prod_mem_hyp_4⟩ := core_arithmetic_prop_lem_3796 d j x₁.length hj
    have hsplit : x₁ ++ y₂ = coreArithmeticDef_626 d j ++ coreArithmeticDef_2622 d j :: (IsCombinatoricsGraphLtPred14 ++ y₂) := by
      rw [hk, h_prod_mem_hyp_4]; simp
    have hr : ∀ a, (coreArithmeticDef_626 d j).getLast? = some a → e ≠ a := by
      intro a ha h_dvd_hyp_70
      have := (List.isChain_append.1 (hm' ▸ hm : PolynomialRingsNs6 (coreArithmeticDef_626 d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this h_dvd_hyp_70.symm
    rw [hsplit, hm', matrix_eq_of_mvpoly_poly_lem_14 _ _ _ (hsplit ▸ h_step_hyp_26672) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact core_arithmetic_eq_lem_19808 j e he hr

end Arithmetic2.MilnorWood.Order
