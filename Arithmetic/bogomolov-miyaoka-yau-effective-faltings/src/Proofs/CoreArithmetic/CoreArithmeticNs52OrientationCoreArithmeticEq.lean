import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

open Filter Arithmetic2.MilnorWood.Order

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem core_arithmetic_eq_zero_lem_226 (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem core_arithmetic_eq_lem_9538 (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    coreArithmeticDef_2784 W h g = -coreArithmeticDef_2784 W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold coreArithmeticDef_2784
  omega

private theorem core_arithmetic_eq_zero_lem_124 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : coreArithmeticDef_2784 W g g = 0 := by
  unfold coreArithmeticDef_2784
  rw [inv_mul_cancel, core_arithmetic_eq_zero_lem_226 hinv]
  ring

private theorem core_arithmetic_eq_zero_lem_970 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : coreArithmeticDef_2784 W 1 g = 0 := by
  unfold coreArithmeticDef_2784
  rw [inv_one, one_mul, core_arithmetic_eq_zero_lem_226 hinv]
  ring

private theorem core_arithmetic_eq_lem_17116 (g h k : Γ) :
    coreArithmeticDef_2784 W g h + coreArithmeticDef_2784 W h k - coreArithmeticDef_2784 W g k = coreArithmeticDef_2784 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold coreArithmeticDef_2784
  rw [e]
  ring

private theorem core_arithmetic_eq_lem_16546 (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    coreArithmeticDef_2784 W a⁻¹ (a⁻¹ * b) = -coreArithmeticDef_2784 W a b := by
  unfold coreArithmeticDef_2784
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem abs_le_lem_328 {e : Γ} (hC : CoreArithmeticStruct516 W e) (a b : Γ) : coreArithmeticDef_2784 W a b ≤ 1 := by
  by_cases ha : a = 1
  · subst ha
    rw [core_arithmetic_eq_zero_lem_970 hC.inv]
    omega
  by_cases hb : b = 1
  · subst hb
    unfold coreArithmeticDef_2784
    rw [mul_one, hC.inv, core_arithmetic_eq_zero_lem_226 hC.inv]
    omega
  by_cases hab : a = b
  · subst hab
    rw [core_arithmetic_eq_zero_lem_124 hC.inv]
    omega
  rcases hC.unit a b ha hb hab with h | h <;> omega

end Orientation

section CMFieldProperties

variable {d : ℕ}

private theorem core_arithmetic_eq_lem_20256 (l l' : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ l') = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem l' := by
  simp [abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_exists_lem_568 (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private theorem core_arithmetic_exists_lem_1280 (y : List (Fin d)) : ∀ x : List (Fin d), PolynomialRingsNs6 x → PolynomialRingsNs6 y →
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

private theorem core_arithmetic_eventually_of_inj_lem (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (P x : ℕ → Order.CoreArithmeticNs212 (d + 2))
    (H : Order.CoreArithmeticNs212 (d + 2)) (L : ℕ) (hP : Function.Injective P)
    (h_step_hyp_35220 : ∀ n, 0 < n → coreArithmeticDef_2784 coreArithmeticDef_330 (P n) H = 1) (hx : ∀ n, (sum_exists_of_lin_indep_lem (x n)).length ≤ L) :
    ∀ᶠ n in atTop, coreArithmeticDef_2784 coreArithmeticDef_330 (P n * x n) H = 1 := by
  have submodule_le_lem_172 : ∀ g : Order.CoreArithmeticNs212 (d + 2), PolynomialRingsNs6 (sum_exists_of_lin_indep_lem g) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem g) = g := fun g =>
    Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g) (hN (d + 2) g).exists
  have hlen : ∀ᶠ n in atTop, (sum_exists_of_lin_indep_lem H).length + L < (sum_exists_of_lin_indep_lem (P n)).length := by
    have hinj : Function.Injective fun n => sum_exists_of_lin_indep_lem (P n) := fun a b e => hP (by
      rw [← (submodule_le_lem_172 (P a)).2, ← (submodule_le_lem_172 (P b)).2]
      exact congrArg abs_sum_exists_of_deg_lem e)
    have hfin : {n | (sum_exists_of_lin_indep_lem (P n)).length ≤ (sum_exists_of_lin_indep_lem H).length + L}.Finite :=
      (List.finite_length_le (Fin (d + 2)) _).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simp only [not_le] at hn
    exact hn
  filter_upwards [hlen, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨h_eq_hyp_7056, hpW⟩ := submodule_le_lem_172 (P n)
  obtain ⟨h_abs_hyp_162, h_mem_hyp_942⟩ := submodule_le_lem_172 H
  obtain ⟨h_step_hyp_16228, hqW⟩ := submodule_le_lem_172 (x n)
  obtain ⟨-, -, -, hsplit, matrix_eq_of_mvpoly_poly_lem_14⟩ := hB (d + 2)
  obtain ⟨x₁, x₂, y₂, hx12, hx2, h_step_hyp_26672, hw⟩ := core_arithmetic_exists_lem_1280 (sum_exists_of_lin_indep_lem (x n)) (sum_exists_of_lin_indep_lem (P n)) h_eq_hyp_7056 h_step_hyp_16228
  obtain ⟨u, v', w', hp, hm, hhead⟩ := hsplit (sum_exists_of_lin_indep_lem (P n)) (sum_exists_of_lin_indep_lem H)
  have l1 := congrArg List.length hx12
  have sqrtNormIntegralDef := congrArg List.length hm
  have core_arithmetic_le_lem_1308 := congrArg List.length hp
  have hxn := hx n
  simp only [List.length_append] at l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308
  obtain ⟨a, v'', rfl⟩ : ∃ a v'', v' = a :: v'' := by
    cases v' with
    | nil => simp at core_arithmetic_le_lem_1308; omega
    | cons a v'' => exact ⟨a, v'', rfl⟩
  have hpre : (u ++ [a]) <+: x₁ := by
    apply List.prefix_of_prefix_length_le (l₃ := sum_exists_of_lin_indep_lem (P n))
    · rw [hp]
      exact ⟨v'', by simp⟩
    · rw [hx12]
      exact List.prefix_append _ _
    · simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨t, ht⟩ := hpre
  have hxy : x₁ ++ y₂ = u ++ a :: (t ++ y₂) := by
    rw [← ht]
    simp
  have e1 := matrix_eq_of_mvpoly_poly_lem_14 u (a :: v'') w' (hp ▸ h_eq_hyp_7056) (hm ▸ h_abs_hyp_162) hhead
  have e2 := matrix_eq_of_mvpoly_poly_lem_14 u (a :: (t ++ y₂)) w' (hxy ▸ h_step_hyp_26672) (hm ▸ h_abs_hyp_162) fun b hb => hhead b (by simpa using hb)
  have hX : abs_sum_exists_of_deg_lem (u ++ a :: (t ++ y₂)) = P n * x n := by
    rw [← hxy, hw, hpW, hqW]
  calc coreArithmeticDef_2784 coreArithmeticDef_330 (P n * x n) H = coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem (u ++ a :: (t ++ y₂))) (abs_sum_exists_of_deg_lem (u ++ w')) := by
        rw [hX, ← hm, h_mem_hyp_942]
    _ = coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem (u ++ a :: v'')) (abs_sum_exists_of_deg_lem (u ++ w')) := by
        rw [e2, e1]
        rfl
    _ = coreArithmeticDef_2784 coreArithmeticDef_330 (P n) H := by rw [← hp, hpW, ← hm, h_mem_hyp_942]
    _ = 1 := h_step_hyp_35220 n hpos

end CMFieldProperties

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
  {S : Finset (Fin (d + 2))}

private theorem core_arithmetic_eq_lem_20422 (hW : IsCombinatoricsGraphMemPred) (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem convex_measure_eq_of_diff_lem (hW : IsCombinatoricsGraphMemPred) (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem core_arithmetic_eq_lem_11000 (hW : IsCombinatoricsGraphMemPred) (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hW d V ε v).2.1

private theorem core_arithmetic_eq_lem_6592 (hW : IsCombinatoricsGraphMemPred) (v : V) : derivDef_8 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem core_arithmetic_eq_lem_24516 (hW : IsCombinatoricsGraphMemPred) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (derivDef_8 ε v g) = combinatoricsGraphDef_16 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem card_eq_lem_540 (hW : IsCombinatoricsGraphMemPred) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (g ^ (Fintype.card V).factorial) = v :=
  ((hW d V ε v).2.2.2.2 g).2.2.2.2.1

private theorem core_arithmetic_eq_lem_1404 (hW : IsCombinatoricsGraphMemPred) (u : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε u g) g⁻¹ = u := by
  rw [← core_arithmetic_eq_lem_20422 hW, mul_inv_cancel, core_arithmetic_eq_lem_11000 hW]

private theorem core_arithmetic_eq_lem_16432 (hW : IsCombinatoricsGraphMemPred) (u : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε (combinatoricsGraphDef_16 ε u g) g⁻¹ = (derivDef_8 ε u g)⁻¹ := by
  have h := convex_measure_eq_of_diff_lem hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, core_arithmetic_eq_lem_6592 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem core_arithmetic_eq_lem_10776 (hW : IsCombinatoricsGraphMemPred) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) (m n : ℤ) :
    derivDef_8 ε v (g ^ (m + n)) = derivDef_8 ε v (g ^ m) * derivDef_8 ε (combinatoricsGraphDef_16 ε v (g ^ m)) (g ^ n) := by
  rw [zpow_add, convex_measure_eq_of_diff_lem hW]

private theorem core_arithmetic_mem_lem_654 (S : Finset (Fin d)) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  unfold coreArithmeticDef_36 abs_sum_exists_of_deg_lem
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem core_arithmetic_prop_lem_494 (hW : IsCombinatoricsGraphMemPred) {u : V} (hu : Closed2 ε S u) :
    Closed2 ε S (combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S)) := by
  obtain ⟨N, hN, h1⟩ := hu
  refine ⟨N, hN, ?_⟩
  have hd : combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ N) = u := by rw [← core_arithmetic_eq_lem_24516 hW, h1, core_arithmetic_eq_lem_11000 hW]
  have e : derivDef_8 ε u (coreArithmeticDef_36 S) * derivDef_8 ε (combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S)) (coreArithmeticDef_36 S ^ N) = derivDef_8 ε u (coreArithmeticDef_36 S) * 1 := by
    rw [← convex_measure_eq_of_diff_lem hW, ← pow_succ', pow_succ, convex_measure_eq_of_diff_lem hW, h1, hd, one_mul, mul_one]
  exact mul_left_cancel e

private theorem core_arithmetic_prop_lem_3178 (hW : IsCombinatoricsGraphMemPred) {u : V} (hu : Closed2 ε S u) (k : ℕ) :
    Closed2 ε S (combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ k)) := by
  induction k with
  | zero => rwa [pow_zero, core_arithmetic_eq_lem_11000 hW]
  | succ k ih =>
    rw [pow_succ, core_arithmetic_eq_lem_20422 hW]
    exact core_arithmetic_prop_lem_494 hW ih

private theorem core_arithmetic_prop_lem_1270 (hW : IsCombinatoricsGraphMemPred) {v : V} (m : ℤ)
    (h : Closed2 ε S (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m))) : Closed2 ε S v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at h
    have hK := Nat.factorial_pos (Fintype.card V)
    have hle : k ≤ k * (Fintype.card V).factorial := Nat.le_mul_of_pos_right k hK
    have e : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ k)) (coreArithmeticDef_36 S ^ (k * (Fintype.card V).factorial - k)) = v := by
      rw [← core_arithmetic_eq_lem_20422 hW, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, card_eq_lem_540 hW]
    have := core_arithmetic_prop_lem_3178 hW h (k * (Fintype.card V).factorial - k)
    rwa [e] at this
  · have e : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ (-(k : ℤ)))) (coreArithmeticDef_36 S ^ k) = v := by
      rw [← core_arithmetic_eq_lem_20422 hW, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, core_arithmetic_eq_lem_11000 hW]
    have := core_arithmetic_prop_lem_3178 hW h k
    rwa [e] at this

private theorem core_arithmetic_ne_lem_152 (hW : IsCombinatoricsGraphMemPred) {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε S v) {m n : ℤ} (hmn : m < n) :
    derivDef_8 ε v (coreArithmeticDef_36 S ^ n) ≠ derivDef_8 ε v (coreArithmeticDef_36 S ^ m) := by
  intro h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
  have e : derivDef_8 ε v (coreArithmeticDef_36 S ^ m) * derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ k) =
      derivDef_8 ε v (coreArithmeticDef_36 S ^ n) := by
    rw [← convex_measure_eq_of_diff_lem hW, ← zpow_natCast, ← hk, ← zpow_add, show m + (n - m) = n by ring]
  apply core_arithmetic_eq_lem_15176
  apply core_arithmetic_prop_lem_1270 hW m
  exact ⟨k, by omega, mul_left_cancel (e.trans (h'.trans (mul_one _).symm))⟩

private theorem core_arithmetic_ne_lem_204 (hW : IsCombinatoricsGraphMemPred) {v : V} (core_arithmetic_eq_lem_15176 : ¬Closed2 ε S v) {j b : ℕ} (h_step_hyp_15650 : j < b) :
    derivDef_8 ε v (coreArithmeticDef_36 S ^ b) ≠ derivDef_8 ε v (coreArithmeticDef_36 S ^ j) := by
  have := core_arithmetic_ne_lem_152 hW core_arithmetic_eq_lem_15176 (m := j) (n := b) (by exact_mod_cast h_step_hyp_15650)
  rwa [zpow_natCast, zpow_natCast] at this

private theorem core_arithmetic_le_lem_3186 (hC : IsCoreArithmeticEqPred12) (hL : MatrixLinearNs1578) (hW : IsCombinatoricsGraphMemPred) {w : V}
    {h : Order.CoreArithmeticNs212 (d + 2)} (hh : h ∈ core_arithmetic_prop_lem_12 S) (N : ℕ)
    (coeff_ne_zero_of_val_lem : ∀ j ≤ N, derivDef_8 ε w h ≠ derivDef_8 ε w (coreArithmeticDef_36 S ^ j)) :
    ∀ n, 0 < n → n ≤ N → coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w (coreArithmeticDef_36 S ^ n)) (derivDef_8 ε w h) = 1 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ hnN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
      refine hL d V ε S w h hh ?_ ?_
      · have := coeff_ne_zero_of_val_lem 0 (by omega)
        rwa [pow_zero, core_arithmetic_eq_lem_6592 hW] at this
      · have := coeff_ne_zero_of_val_lem 1 (by omega)
        rwa [pow_one] at this
    · have ihn := ih hpos (by omega)
      have hB : derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1)) =
          derivDef_8 ε w (coreArithmeticDef_36 S ^ n) * derivDef_8 ε (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n)) (coreArithmeticDef_36 S) := by
        rw [pow_succ, convex_measure_eq_of_diff_lem hW]
      have hH : derivDef_8 ε w h =
          derivDef_8 ε w (coreArithmeticDef_36 S ^ n) * derivDef_8 ε (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n)) ((coreArithmeticDef_36 S ^ n)⁻¹ * h) := by
        rw [← convex_measure_eq_of_diff_lem hW, mul_inv_cancel_left]
      have hh' : (coreArithmeticDef_36 S ^ n)⁻¹ * h ∈ core_arithmetic_prop_lem_12 S :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (core_arithmetic_mem_lem_654 S) n)) hh
      have h_eq_hyp_4524 := hL d V ε S (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n)) _ hh'
        (fun e => coeff_ne_zero_of_val_lem n (by omega) (by rw [hH, e, mul_one]))
        (fun e => coeff_ne_zero_of_val_lem (n + 1) hnN (by rw [hH, hB, e]))
      have h_card_exists_hyp := core_arithmetic_eq_lem_17116 (W := coreArithmeticDef_330) (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))
        (derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1))) (derivDef_8 ε w h)
      have e1 : (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))⁻¹ * derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1)) =
          derivDef_8 ε (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n)) (coreArithmeticDef_36 S) := by
        rw [hB, inv_mul_cancel_left]
      have e2 : (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))⁻¹ * derivDef_8 ε w h =
          derivDef_8 ε (combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n)) ((coreArithmeticDef_36 S ^ n)⁻¹ * h) := by
        rw [← hH.symm, inv_mul_cancel_left]
      rw [e1, e2, h_eq_hyp_4524, ihn] at h_card_exists_hyp
      have h1 := abs_le_lem_328 (hC d) (derivDef_8 ε w (coreArithmeticDef_36 S ^ n)) (derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1)))
      have h2 := abs_le_lem_328 (hC d) (derivDef_8 ε w (coreArithmeticDef_36 S ^ (n + 1))) (derivDef_8 ε w h)
      omega

private theorem core_arithmetic_eq_lem_7994 (hC : IsCoreArithmeticEqPred12) (hL : MatrixLinearNs1578) (hW : IsCombinatoricsGraphMemPred) {w : V}
    {h : Order.CoreArithmeticNs212 (d + 2)} (hh : h ∈ core_arithmetic_prop_lem_12 S) (hoff : MatrixLinearNs2764 ε S w h) {n : ℕ} (hn : 0 < n) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w (coreArithmeticDef_36 S ^ n)) (derivDef_8 ε w h) = 1 :=
  core_arithmetic_le_lem_3186 hC hL hW hh n (fun j _ e => hoff j (by rw [e, zpow_natCast])) n hn le_rfl

private theorem core_arithmetic_eq_zero_lem_648 (hC : IsCoreArithmeticEqPred12) (hL : MatrixLinearNs1578) (hW : IsCombinatoricsGraphMemPred) {v : V}
    {h : Order.CoreArithmeticNs212 (d + 2)} (hh : h ∈ core_arithmetic_prop_lem_12 S) (hoff : MatrixLinearNs2764 ε S v h) (m : ℤ) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ m)) (derivDef_8 ε v h) = if 0 < m then 1 else if m = 0 then 0 else -1 := by
  split_ifs with hm hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [zpow_natCast]
    exact core_arithmetic_eq_lem_7994 hC hL hW hh hoff (by omega)
  · subst hm0
    simp [core_arithmetic_eq_lem_6592 hW, core_arithmetic_eq_zero_lem_970 (hC d).inv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hdu : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ (-m)) = v := by
      rw [← core_arithmetic_eq_lem_20422 hW, ← zpow_add, add_neg_cancel, zpow_zero, core_arithmetic_eq_lem_11000 hW]
    have h_mem_hyp_2724 : derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ (-m)) = (derivDef_8 ε v (coreArithmeticDef_36 S ^ m))⁻¹ := by
      rw [zpow_neg]
      exact core_arithmetic_eq_lem_16432 hW v _
    have hh' : coreArithmeticDef_36 S ^ (-m) * h ∈ core_arithmetic_prop_lem_12 S :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (core_arithmetic_mem_lem_654 S) _) hh
    have h_step_hyp_28732 : derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ (-m) * h) =
        (derivDef_8 ε v (coreArithmeticDef_36 S ^ m))⁻¹ * derivDef_8 ε v h := by
      rw [convex_measure_eq_of_diff_lem hW, h_mem_hyp_2724, hdu]
    have h_step_hyp_20590 : MatrixLinearNs2764 ε S (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ (-m) * h) := by
      intro j e
      apply hoff (m + j)
      rw [core_arithmetic_eq_lem_10776 hW, ← e, h_step_hyp_28732, mul_inv_cancel_left]
    have := core_arithmetic_eq_lem_7994 hC hL hW hh' h_step_hyp_20590 (n := k) (by omega)
    rw [h_step_hyp_28732, ← zpow_natCast, ← hk, h_mem_hyp_2724, core_arithmetic_eq_lem_16546 (hC d).inv] at this
    omega

private theorem witt_subspace_prop_lem_976 (hW : IsCombinatoricsGraphMemPred) {v : V} {h : Order.CoreArithmeticNs212 (d + 2)} (hoff : MatrixLinearNs2764 ε S v h) :
    MatrixLinearNs2764 ε S (combinatoricsGraphDef_16 ε v h) h⁻¹ := by
  intro k e
  have hinv : derivDef_8 ε (combinatoricsGraphDef_16 ε v h) h⁻¹ = (derivDef_8 ε v h)⁻¹ := core_arithmetic_eq_lem_16432 hW v h
  have hd : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v h) (coreArithmeticDef_36 S ^ k) = v := by
    rw [← core_arithmetic_eq_lem_24516 hW _ (coreArithmeticDef_36 S ^ k), ← e, core_arithmetic_eq_lem_24516 hW, core_arithmetic_eq_lem_1404 hW]
  have := convex_measure_eq_of_diff_lem hW (ε := ε) (combinatoricsGraphDef_16 ε v h) (coreArithmeticDef_36 S ^ k) (coreArithmeticDef_36 S ^ (-k))
  rw [← zpow_add, add_neg_cancel, zpow_zero, core_arithmetic_eq_lem_6592 hW, hd, ← e, hinv] at this
  exact hoff (-k) (inv_mul_eq_one.mp this.symm)

private theorem core_arithmetic_eq_lem_5788 (hC : IsCoreArithmeticEqPred12) (hL : MatrixLinearNs1578) (hW : IsCombinatoricsGraphMemPred) {w : V}
    (hw : ¬Closed2 ε S w) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w (coreArithmeticDef_36 S ^ a)) (derivDef_8 ε w (coreArithmeticDef_36 S ^ b)) = 1 :=
  core_arithmetic_le_lem_3186 hC hL hW (Subgroup.pow_mem _ (core_arithmetic_mem_lem_654 S) b) (b - 1)
    (fun j hj => core_arithmetic_ne_lem_204 hW hw (by omega)) a ha (by omega)

private theorem core_arithmetic_eq_lem_8124 (hC : IsCoreArithmeticEqPred12) (hL : MatrixLinearNs1578) (hW : IsCombinatoricsGraphMemPred) {v : V}
    (core_arithmetic_eq_lem_15176 : ¬Closed2 ε S v) {m n : ℤ} (hmn : m < n) (hs : 0 < m ∨ n < 0) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ m)) (derivDef_8 ε v (coreArithmeticDef_36 S ^ n)) = 1 := by
  rcases hs with hm | hn
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (hm.trans hmn).le
    rw [zpow_natCast, zpow_natCast]
    exact core_arithmetic_eq_lem_5788 hC hL hW core_arithmetic_eq_lem_15176 (by omega) (by omega)
  · have hu : ¬Closed2 ε S (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) := fun h => core_arithmetic_eq_lem_15176 (core_arithmetic_prop_lem_1270 hW m h)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have e1 : derivDef_8 ε v (coreArithmeticDef_36 S ^ m) * derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ a) =
        derivDef_8 ε v (coreArithmeticDef_36 S ^ n) := by
      rw [← convex_measure_eq_of_diff_lem hW, ← zpow_natCast, ← ha, ← zpow_add, show m + (n - m) = n by ring]
    have e2 : derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ b) = (derivDef_8 ε v (coreArithmeticDef_36 S ^ m))⁻¹ := by
      rw [← zpow_natCast, ← hb, zpow_neg]
      exact core_arithmetic_eq_lem_16432 hW v _
    have h1 := core_arithmetic_eq_lem_5788 hC hL hW hu (a := a) (b := b) (by omega) (by omega)
    rw [e2] at h1
    have h2 := core_arithmetic_eq_lem_16546 (hC d).inv (derivDef_8 ε v (coreArithmeticDef_36 S ^ m))⁻¹
      (derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ a))
    rw [inv_inv, e1] at h2
    have h3 := core_arithmetic_eq_lem_9538 (hC d).inv (derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ m)) (coreArithmeticDef_36 S ^ a))
      (derivDef_8 ε v (coreArithmeticDef_36 S ^ m))⁻¹
    omega

end Walks

theorem MatrixLinearNs498 : IsCoreArithmeticEqPred972 := by
  intro hN hB hC hW hL d V _ _ ε S v
  refine ⟨fun core_arithmetic_eq_lem_15176 => ⟨fun m n e => ?_, fun m n hmn hs => core_arithmetic_eq_lem_8124 hC hL hW core_arithmetic_eq_lem_15176 hmn hs⟩,
    fun h hh hoff => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
    · exact core_arithmetic_ne_lem_152 hW core_arithmetic_eq_lem_15176 hlt e.symm
    · exact core_arithmetic_ne_lem_152 hW core_arithmetic_eq_lem_15176 hlt e
  have h_eq_hyp_4366 := witt_subspace_prop_lem_976 hW hoff
  have h_mem_hyp_3028 : h⁻¹ ∈ core_arithmetic_prop_lem_12 S := Subgroup.inv_mem _ hh
  have hinv : derivDef_8 ε (combinatoricsGraphDef_16 ε v h) h⁻¹ = (derivDef_8 ε v h)⁻¹ := core_arithmetic_eq_lem_16432 hW v h
  have core_arithmetic_eq_lem_15176 : ¬Closed2 ε S v := by
    rintro ⟨N, val_fld_4070, h1⟩
    have := core_arithmetic_eq_lem_7994 hC hL hW hh hoff val_fld_4070
    rw [h1, core_arithmetic_eq_zero_lem_970 (hC d).inv] at this
    omega
  have hright : ∀ n : ℕ, 0 < n → coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v h) (derivDef_8 ε v (h * coreArithmeticDef_36 S ^ n)) = 1 := by
    intro n hn
    have h1 := core_arithmetic_eq_lem_7994 hC hL hW h_mem_hyp_3028 h_eq_hyp_4366 hn
    have h2 := core_arithmetic_eq_lem_16546 (hC d).inv (derivDef_8 ε v h)⁻¹ (derivDef_8 ε (combinatoricsGraphDef_16 ε v h) (coreArithmeticDef_36 S ^ n))
    rw [inv_inv, hinv, core_arithmetic_eq_lem_9538 (hC d).inv] at *
    rw [convex_measure_eq_of_diff_lem hW]
    omega
  refine ⟨core_arithmetic_eq_lem_15176, ?_, fun n hn => ⟨core_arithmetic_eq_lem_7994 hC hL hW hh hoff hn, hright n hn⟩, fun g => ?_,
    fun g hg h_ne_hyp_26 n w hw => ?_⟩
  · rintro ⟨N, val_fld_4070, h1⟩
    have := core_arithmetic_eq_lem_7994 hC hL hW h_mem_hyp_3028 h_eq_hyp_4366 val_fld_4070
    rw [h1, core_arithmetic_eq_zero_lem_970 (hC d).inv] at this
    omega
  · have h_inj_hyp_2 : Function.Injective fun n : ℕ => derivDef_8 ε v (coreArithmeticDef_36 S ^ n) := by
      intro a b e
      by_contra coeff_ne_zero_of_val_lem
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
      · exact core_arithmetic_ne_lem_204 hW core_arithmetic_eq_lem_15176 hlt e.symm
      · exact core_arithmetic_ne_lem_204 hW core_arithmetic_eq_lem_15176 hlt e
    have := core_arithmetic_eventually_of_inj_lem hN hB (fun n => derivDef_8 ε v (coreArithmeticDef_36 S ^ n))
      (fun n => derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ n)) g) (derivDef_8 ε v h)
      (Finset.univ.sup fun w => (sum_exists_of_lin_indep_lem (derivDef_8 ε w g)).length) h_inj_hyp_2
      (fun n hn => core_arithmetic_eq_lem_7994 hC hL hW hh hoff hn)
      (fun n => Finset.le_sup (f := fun w => (sum_exists_of_lin_indep_lem (derivDef_8 ε w g)).length) (Finset.mem_univ _))
    filter_upwards [this] with n hn
    rwa [convex_measure_eq_of_diff_lem hW]
  · have eg : derivDef_8 ε w (coreArithmeticDef_36 S ^ n * g) = derivDef_8 ε w (coreArithmeticDef_36 S ^ n) * derivDef_8 ε v g := by
      rw [convex_measure_eq_of_diff_lem hW, hw]
    have artin_galois_eq_lem_8148 : derivDef_8 ε w (coreArithmeticDef_36 S ^ n * h) = derivDef_8 ε w (coreArithmeticDef_36 S ^ n) * derivDef_8 ε v h := by
      rw [convex_measure_eq_of_diff_lem hW, hw]
    have hQ : (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))⁻¹ = derivDef_8 ε v (coreArithmeticDef_36 S ^ (-n)) := by
      rw [← hw, zpow_neg]
      exact (core_arithmetic_eq_lem_16432 hW w _).symm
    have h_card_exists_hyp := core_arithmetic_eq_lem_17116 (W := coreArithmeticDef_330) (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))
      (derivDef_8 ε w (coreArithmeticDef_36 S ^ n) * derivDef_8 ε v g) (derivDef_8 ε w (coreArithmeticDef_36 S ^ n) * derivDef_8 ε v h)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at h_card_exists_hyp
    have hg' := core_arithmetic_eq_lem_16546 (hC d).inv (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))⁻¹ (derivDef_8 ε v g)
    have hh' := core_arithmetic_eq_lem_16546 (hC d).inv (derivDef_8 ε w (coreArithmeticDef_36 S ^ n))⁻¹ (derivDef_8 ε v h)
    rw [inv_inv, hQ, core_arithmetic_eq_zero_lem_648 hC hL hW hg h_ne_hyp_26] at hg'
    rw [inv_inv, hQ, core_arithmetic_eq_zero_lem_648 hC hL hW hh hoff] at hh'
    rw [eg, artin_galois_eq_lem_8148]
    omega

end Arithmetic2.MilnorWood.CoreArithmeticNs52
