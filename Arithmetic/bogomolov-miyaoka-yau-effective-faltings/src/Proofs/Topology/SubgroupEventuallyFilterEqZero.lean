import Proofs.General.AuxLemmas866

open Filter aux_sym_5167.aux_sym_7962.Order

namespace aux_sym_5167.aux_sym_7962.AuxNs102

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem aux_eq_zero_lem_453 (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem aux_eq_lem_6138 (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    aux_decl_989 W h g = -aux_decl_989 W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold aux_decl_989
  omega

private theorem aux_eq_zero_lem_248 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : aux_decl_989 W g g = 0 := by
  unfold aux_decl_989
  rw [inv_mul_cancel, aux_eq_zero_lem_453 hinv]
  ring

private theorem aux_sym_9872 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : aux_decl_989 W 1 g = 0 := by
  unfold aux_decl_989
  rw [inv_one, one_mul, aux_eq_zero_lem_453 hinv]
  ring

private theorem aux_eq_lem_11054 (g h k : Γ) :
    aux_decl_989 W g h + aux_decl_989 W h k - aux_decl_989 W g k = aux_decl_989 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold aux_decl_989
  rw [e]
  ring

private theorem aux_eq_lem_10671 (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    aux_decl_989 W a⁻¹ (a⁻¹ * b) = -aux_decl_989 W a b := by
  unfold aux_decl_989
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem aux_le_lem_1434 {e : Γ} (hC : SubgroupStruct W e) (a b : Γ) : aux_decl_989 W a b ≤ 1 := by
  by_cases ha : a = 1
  · subst ha
    rw [aux_sym_9872 hC.inv]
    omega
  by_cases hb : b = 1
  · subst hb
    unfold aux_decl_989
    rw [mul_one, hC.inv, aux_eq_zero_lem_453 hC.inv]
    omega
  by_cases hab : a = b
  · subst hab
    rw [aux_eq_zero_lem_248 hC.inv]
    omega
  rcases hC.unit a b ha hb hab with h | h <;> omega

end Orientation

section aux_sym_8238

variable {d : ℕ}

private theorem eq_of_list_lem_117 (l l' : List (Fin d)) : aux_sym_133 (l ++ l') = aux_sym_133 l * aux_sym_133 l' := by
  simp [aux_sym_133]

private theorem aux_lem_13590 (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private theorem list_le_lem_17 (y : List (Fin d)) : ∀ x : List (Fin d), aux_sym_22 x → aux_sym_22 y →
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

private theorem eventually_filter_eq_lem_5 (hN : AuxNs40) (hB : AuxNs364) (P x : ℕ → Order.aux_sym_348 (d + 2))
    (H : Order.aux_sym_348 (d + 2)) (L : ℕ) (hP : Function.Injective P)
    (h_step_31056 : ∀ n, 0 < n → aux_decl_989 aux_decl_501 (P n) H = 1) (hx : ∀ n, (aux_sym_1319 (x n)).length ≤ L) :
    ∀ᶠ n in atTop, aux_decl_989 aux_decl_501 (P n * x n) H = 1 := by
  have aux_sym_6672 : ∀ g : Order.aux_sym_348 (d + 2), aux_sym_22 (aux_sym_1319 g) ∧ aux_sym_133 (aux_sym_1319 g) = g := fun g =>
    Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = g) (hN (d + 2) g).exists
  have hlen : ∀ᶠ n in atTop, (aux_sym_1319 H).length + L < (aux_sym_1319 (P n)).length := by
    have hinj : Function.Injective fun n => aux_sym_1319 (P n) := fun a b e => hP (by
      rw [← (aux_sym_6672 (P a)).2, ← (aux_sym_6672 (P b)).2]
      exact congrArg aux_sym_133 e)
    have hfin : {n | (aux_sym_1319 (P n)).length ≤ (aux_sym_1319 H).length + L}.Finite :=
      (List.finite_length_le (Fin (d + 2)) _).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simp only [not_le] at hn
    exact hn
  filter_upwards [hlen, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨h_step_40546, hpW⟩ := aux_sym_6672 (P n)
  obtain ⟨h_step_53201, h_step_11741⟩ := aux_sym_6672 H
  obtain ⟨h_step_14299, hqW⟩ := aux_sym_6672 (x n)
  obtain ⟨-, -, -, hsplit, aux_sym_6598⟩ := hB (d + 2)
  obtain ⟨x₁, x₂, y₂, hx12, hx2, h_step_23599, hw⟩ := list_le_lem_17 (aux_sym_1319 (x n)) (aux_sym_1319 (P n)) h_step_40546 h_step_14299
  obtain ⟨u, v', w', hp, hm, hhead⟩ := hsplit (aux_sym_1319 (P n)) (aux_sym_1319 H)
  have l1 := congrArg List.length hx12
  have aux_sym_1247 := congrArg List.length hm
  have aux_sym_2187 := congrArg List.length hp
  have hxn := hx n
  simp only [List.length_append] at l1 aux_sym_1247 aux_sym_2187
  obtain ⟨a, v'', rfl⟩ : ∃ a v'', v' = a :: v'' := by
    cases v' with
    | nil => simp at aux_sym_2187; omega
    | cons a v'' => exact ⟨a, v'', rfl⟩
  have hpre : (u ++ [a]) <+: x₁ := by
    apply List.prefix_of_prefix_length_le (l₃ := aux_sym_1319 (P n))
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
  have e1 := aux_sym_6598 u (a :: v'') w' (hp ▸ h_step_40546) (hm ▸ h_step_53201) hhead
  have e2 := aux_sym_6598 u (a :: (t ++ y₂)) w' (hxy ▸ h_step_23599) (hm ▸ h_step_53201) fun b hb => hhead b (by simpa using hb)
  have hX : aux_sym_133 (u ++ a :: (t ++ y₂)) = P n * x n := by
    rw [← hxy, hw, hpW, hqW]
  calc aux_decl_989 aux_decl_501 (P n * x n) H = aux_decl_989 aux_decl_501 (aux_sym_133 (u ++ a :: (t ++ y₂))) (aux_sym_133 (u ++ w')) := by
        rw [hX, ← hm, h_step_11741]
    _ = aux_decl_989 aux_decl_501 (aux_sym_133 (u ++ a :: v'')) (aux_sym_133 (u ++ w')) := by
        rw [e2, e1]
        rfl
    _ = aux_decl_989 aux_decl_501 (P n) H := by rw [← hp, hpW, ← hm, h_step_11741]
    _ = 1 := h_step_31056 n hpos

end aux_sym_8238

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
  {S : Finset (Fin (d + 2))}

private theorem aux_sym_8793 (hW : cardDef_3) (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem aux_sym_754 (hW : cardDef_3) (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem aux_sym_4883 (hW : cardDef_3) (v : V) : auxDef_106 ε v 1 = v := (hW d V ε v).2.1

private theorem aux_sym_2978 (hW : cardDef_3) (v : V) : aux_sym_310 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem aux_eq_lem_15783 (hW : cardDef_3) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (aux_sym_310 ε v g) = auxDef_106 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem card_eq_lem_160 (hW : cardDef_3) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (g ^ (Fintype.card V).factorial) = v :=
  ((hW d V ε v).2.2.2.2 g).2.2.2.2.1

private theorem aux_eq_lem_1007 (hW : cardDef_3) (u : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε (auxDef_106 ε u g) g⁻¹ = u := by
  rw [← aux_sym_8793 hW, mul_inv_cancel, aux_sym_4883 hW]

private theorem aux_eq_lem_10608 (hW : cardDef_3) (u : V) (g : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε (auxDef_106 ε u g) g⁻¹ = (aux_sym_310 ε u g)⁻¹ := by
  have h := aux_sym_754 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, aux_sym_2978 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem aux_eq_lem_6934 (hW : cardDef_3) (v : V) (g : Order.aux_sym_348 (d + 2)) (m n : ℤ) :
    aux_sym_310 ε v (g ^ (m + n)) = aux_sym_310 ε v (g ^ m) * aux_sym_310 ε (auxDef_106 ε v (g ^ m)) (g ^ n) := by
  rw [zpow_add, aux_sym_754 hW]

private theorem aux_sym_5626 (S : Finset (Fin d)) : aux_sym_160 S ∈ aux_sym_60 S := by
  unfold aux_sym_160 aux_sym_133
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem aux_lem_3982 (hW : cardDef_3) {u : V} (hu : aux_sym_223 ε S u) :
    aux_sym_223 ε S (auxDef_106 ε u (aux_sym_160 S)) := by
  obtain ⟨N, hN, h1⟩ := hu
  refine ⟨N, hN, ?_⟩
  have hd : auxDef_106 ε u (aux_sym_160 S ^ N) = u := by rw [← aux_eq_lem_15783 hW, h1, aux_sym_4883 hW]
  have e : aux_sym_310 ε u (aux_sym_160 S) * aux_sym_310 ε (auxDef_106 ε u (aux_sym_160 S)) (aux_sym_160 S ^ N) = aux_sym_310 ε u (aux_sym_160 S) * 1 := by
    rw [← aux_sym_754 hW, ← pow_succ', pow_succ, aux_sym_754 hW, h1, hd, one_mul, mul_one]
  exact mul_left_cancel e

private theorem aux_lem_27208 (hW : cardDef_3) {u : V} (hu : aux_sym_223 ε S u) (k : ℕ) :
    aux_sym_223 ε S (auxDef_106 ε u (aux_sym_160 S ^ k)) := by
  induction k with
  | zero => rwa [pow_zero, aux_sym_4883 hW]
  | succ k ih =>
    rw [pow_succ, aux_sym_8793 hW]
    exact aux_lem_3982 hW ih

private theorem aux_lem_10782 (hW : cardDef_3) {v : V} (m : ℤ)
    (h : aux_sym_223 ε S (auxDef_106 ε v (aux_sym_160 S ^ m))) : aux_sym_223 ε S v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at h
    have hK := Nat.factorial_pos (Fintype.card V)
    have hle : k ≤ k * (Fintype.card V).factorial := Nat.le_mul_of_pos_right k hK
    have e : auxDef_106 ε (auxDef_106 ε v (aux_sym_160 S ^ k)) (aux_sym_160 S ^ (k * (Fintype.card V).factorial - k)) = v := by
      rw [← aux_sym_8793 hW, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, card_eq_lem_160 hW]
    have := aux_lem_27208 hW h (k * (Fintype.card V).factorial - k)
    rwa [e] at this
  · have e : auxDef_106 ε (auxDef_106 ε v (aux_sym_160 S ^ (-(k : ℤ)))) (aux_sym_160 S ^ k) = v := by
      rw [← aux_sym_8793 hW, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, aux_sym_4883 hW]
    have := aux_lem_27208 hW h k
    rwa [e] at this

private theorem aux_ne_lem_142 (hW : cardDef_3) {v : V} (aux_sym_6589 : ¬aux_sym_223 ε S v) {m n : ℤ} (hmn : m < n) :
    aux_sym_310 ε v (aux_sym_160 S ^ n) ≠ aux_sym_310 ε v (aux_sym_160 S ^ m) := by
  intro h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
  have e : aux_sym_310 ε v (aux_sym_160 S ^ m) * aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ k) =
      aux_sym_310 ε v (aux_sym_160 S ^ n) := by
    rw [← aux_sym_754 hW, ← zpow_natCast, ← hk, ← zpow_add, show m + (n - m) = n by ring]
  apply aux_sym_6589
  apply aux_lem_10782 hW m
  exact ⟨k, by omega, mul_left_cancel (e.trans (h'.trans (mul_one _).symm))⟩

private theorem aux_ne_lem_213 (hW : cardDef_3) {v : V} (aux_sym_6589 : ¬aux_sym_223 ε S v) {j b : ℕ} (h_step_13812 : j < b) :
    aux_sym_310 ε v (aux_sym_160 S ^ b) ≠ aux_sym_310 ε v (aux_sym_160 S ^ j) := by
  have := aux_ne_lem_142 hW aux_sym_6589 (m := j) (n := b) (by exact_mod_cast h_step_13812)
  rwa [zpow_natCast, zpow_natCast] at this

private theorem aux_le_lem_4904 (hC : finsetDef_7) (hL : AuxNs3908) (hW : cardDef_3) {w : V}
    {h : Order.aux_sym_348 (d + 2)} (hh : h ∈ aux_sym_60 S) (N : ℕ)
    (aux_sym_8036 : ∀ j ≤ N, aux_sym_310 ε w h ≠ aux_sym_310 ε w (aux_sym_160 S ^ j)) :
    ∀ n, 0 < n → n ≤ N → aux_decl_989 aux_decl_501 (aux_sym_310 ε w (aux_sym_160 S ^ n)) (aux_sym_310 ε w h) = 1 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ hnN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
      refine hL d V ε S w h hh ?_ ?_
      · have := aux_sym_8036 0 (by omega)
        rwa [pow_zero, aux_sym_2978 hW] at this
      · have := aux_sym_8036 1 (by omega)
        rwa [pow_one] at this
    · have ihn := ih hpos (by omega)
      have hB : aux_sym_310 ε w (aux_sym_160 S ^ (n + 1)) =
          aux_sym_310 ε w (aux_sym_160 S ^ n) * aux_sym_310 ε (auxDef_106 ε w (aux_sym_160 S ^ n)) (aux_sym_160 S) := by
        rw [pow_succ, aux_sym_754 hW]
      have hH : aux_sym_310 ε w h =
          aux_sym_310 ε w (aux_sym_160 S ^ n) * aux_sym_310 ε (auxDef_106 ε w (aux_sym_160 S ^ n)) ((aux_sym_160 S ^ n)⁻¹ * h) := by
        rw [← aux_sym_754 hW, mul_inv_cancel_left]
      have hh' : (aux_sym_160 S ^ n)⁻¹ * h ∈ aux_sym_60 S :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (aux_sym_5626 S) n)) hh
      have h_step_26215 := hL d V ε S (auxDef_106 ε w (aux_sym_160 S ^ n)) _ hh'
        (fun e => aux_sym_8036 n (by omega) (by rw [hH, e, mul_one]))
        (fun e => aux_sym_8036 (n + 1) hnN (by rw [hH, hB, e]))
      have h_step_45800 := aux_eq_lem_11054 (W := aux_decl_501) (aux_sym_310 ε w (aux_sym_160 S ^ n))
        (aux_sym_310 ε w (aux_sym_160 S ^ (n + 1))) (aux_sym_310 ε w h)
      have e1 : (aux_sym_310 ε w (aux_sym_160 S ^ n))⁻¹ * aux_sym_310 ε w (aux_sym_160 S ^ (n + 1)) =
          aux_sym_310 ε (auxDef_106 ε w (aux_sym_160 S ^ n)) (aux_sym_160 S) := by
        rw [hB, inv_mul_cancel_left]
      have e2 : (aux_sym_310 ε w (aux_sym_160 S ^ n))⁻¹ * aux_sym_310 ε w h =
          aux_sym_310 ε (auxDef_106 ε w (aux_sym_160 S ^ n)) ((aux_sym_160 S ^ n)⁻¹ * h) := by
        rw [← hH.symm, inv_mul_cancel_left]
      rw [e1, e2, h_step_26215, ihn] at h_step_45800
      have h1 := aux_le_lem_1434 (hC d) (aux_sym_310 ε w (aux_sym_160 S ^ n)) (aux_sym_310 ε w (aux_sym_160 S ^ (n + 1)))
      have h2 := aux_le_lem_1434 (hC d) (aux_sym_310 ε w (aux_sym_160 S ^ (n + 1))) (aux_sym_310 ε w h)
      omega

private theorem aux_eq_lem_5175 (hC : finsetDef_7) (hL : AuxNs3908) (hW : cardDef_3) {w : V}
    {h : Order.aux_sym_348 (d + 2)} (hh : h ∈ aux_sym_60 S) (hoff : aux_sym_10349 ε S w h) {n : ℕ} (hn : 0 < n) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε w (aux_sym_160 S ^ n)) (aux_sym_310 ε w h) = 1 :=
  aux_le_lem_4904 hC hL hW hh n (fun j _ e => hoff j (by rw [e, zpow_natCast])) n hn le_rfl

private theorem aux_eq_zero_lem_1341 (hC : finsetDef_7) (hL : AuxNs3908) (hW : cardDef_3) {v : V}
    {h : Order.aux_sym_348 (d + 2)} (hh : h ∈ aux_sym_60 S) (hoff : aux_sym_10349 ε S v h) (m : ℤ) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ m)) (aux_sym_310 ε v h) = if 0 < m then 1 else if m = 0 then 0 else -1 := by
  split_ifs with hm hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [zpow_natCast]
    exact aux_eq_lem_5175 hC hL hW hh hoff (by omega)
  · subst hm0
    simp [aux_sym_2978 hW, aux_sym_9872 (hC d).inv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hdu : auxDef_106 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ (-m)) = v := by
      rw [← aux_sym_8793 hW, ← zpow_add, add_neg_cancel, zpow_zero, aux_sym_4883 hW]
    have h_step_35370 : aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ (-m)) = (aux_sym_310 ε v (aux_sym_160 S ^ m))⁻¹ := by
      rw [zpow_neg]
      exact aux_eq_lem_10608 hW v _
    have hh' : aux_sym_160 S ^ (-m) * h ∈ aux_sym_60 S :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (aux_sym_5626 S) _) hh
    have h_step_25383 : aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ (-m) * h) =
        (aux_sym_310 ε v (aux_sym_160 S ^ m))⁻¹ * aux_sym_310 ε v h := by
      rw [aux_sym_754 hW, h_step_35370, hdu]
    have h_step_18213 : aux_sym_10349 ε S (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ (-m) * h) := by
      intro j e
      apply hoff (m + j)
      rw [aux_eq_lem_6934 hW, ← e, h_step_25383, mul_inv_cancel_left]
    have := aux_eq_lem_5175 hC hL hW hh' h_step_18213 (n := k) (by omega)
    rw [h_step_25383, ← zpow_natCast, ← hk, h_step_35370, aux_eq_lem_10671 (hC d).inv] at this
    omega

private theorem aux_lem_31859 (hW : cardDef_3) {v : V} {h : Order.aux_sym_348 (d + 2)} (hoff : aux_sym_10349 ε S v h) :
    aux_sym_10349 ε S (auxDef_106 ε v h) h⁻¹ := by
  intro k e
  have hinv : aux_sym_310 ε (auxDef_106 ε v h) h⁻¹ = (aux_sym_310 ε v h)⁻¹ := aux_eq_lem_10608 hW v h
  have hd : auxDef_106 ε (auxDef_106 ε v h) (aux_sym_160 S ^ k) = v := by
    rw [← aux_eq_lem_15783 hW _ (aux_sym_160 S ^ k), ← e, aux_eq_lem_15783 hW, aux_eq_lem_1007 hW]
  have := aux_sym_754 hW (ε := ε) (auxDef_106 ε v h) (aux_sym_160 S ^ k) (aux_sym_160 S ^ (-k))
  rw [← zpow_add, add_neg_cancel, zpow_zero, aux_sym_2978 hW, hd, ← e, hinv] at this
  exact hoff (-k) (inv_mul_eq_one.mp this.symm)

private theorem aux_eq_lem_3819 (hC : finsetDef_7) (hL : AuxNs3908) (hW : cardDef_3) {w : V}
    (hw : ¬aux_sym_223 ε S w) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε w (aux_sym_160 S ^ a)) (aux_sym_310 ε w (aux_sym_160 S ^ b)) = 1 :=
  aux_le_lem_4904 hC hL hW (Subgroup.pow_mem _ (aux_sym_5626 S) b) (b - 1)
    (fun j hj => aux_ne_lem_213 hW hw (by omega)) a ha (by omega)

private theorem aux_eq_lem_5257 (hC : finsetDef_7) (hL : AuxNs3908) (hW : cardDef_3) {v : V}
    (aux_sym_6589 : ¬aux_sym_223 ε S v) {m n : ℤ} (hmn : m < n) (hs : 0 < m ∨ n < 0) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ m)) (aux_sym_310 ε v (aux_sym_160 S ^ n)) = 1 := by
  rcases hs with hm | hn
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (hm.trans hmn).le
    rw [zpow_natCast, zpow_natCast]
    exact aux_eq_lem_3819 hC hL hW aux_sym_6589 (by omega) (by omega)
  · have hu : ¬aux_sym_223 ε S (auxDef_106 ε v (aux_sym_160 S ^ m)) := fun h => aux_sym_6589 (aux_lem_10782 hW m h)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have e1 : aux_sym_310 ε v (aux_sym_160 S ^ m) * aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ a) =
        aux_sym_310 ε v (aux_sym_160 S ^ n) := by
      rw [← aux_sym_754 hW, ← zpow_natCast, ← ha, ← zpow_add, show m + (n - m) = n by ring]
    have e2 : aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ b) = (aux_sym_310 ε v (aux_sym_160 S ^ m))⁻¹ := by
      rw [← zpow_natCast, ← hb, zpow_neg]
      exact aux_eq_lem_10608 hW v _
    have h1 := aux_eq_lem_3819 hC hL hW hu (a := a) (b := b) (by omega) (by omega)
    rw [e2] at h1
    have h2 := aux_eq_lem_10671 (hC d).inv (aux_sym_310 ε v (aux_sym_160 S ^ m))⁻¹
      (aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ a))
    rw [inv_inv, e1] at h2
    have h3 := aux_eq_lem_6138 (hC d).inv (aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ m)) (aux_sym_160 S ^ a))
      (aux_sym_310 ε v (aux_sym_160 S ^ m))⁻¹
    omega

end Walks

theorem AuxNs1343 : auxDef_4602 := by
  intro hN hB hC hW hL d V _ _ ε S v
  refine ⟨fun aux_sym_6589 => ⟨fun m n e => ?_, fun m n hmn hs => aux_eq_lem_5257 hC hL hW aux_sym_6589 hmn hs⟩,
    fun h hh hoff => ?_⟩
  · by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
    · exact aux_ne_lem_142 hW aux_sym_6589 hlt e.symm
    · exact aux_ne_lem_142 hW aux_sym_6589 hlt e
  have h_step_24836 := aux_lem_31859 hW hoff
  have h_step_39001 : h⁻¹ ∈ aux_sym_60 S := Subgroup.inv_mem _ hh
  have hinv : aux_sym_310 ε (auxDef_106 ε v h) h⁻¹ = (aux_sym_310 ε v h)⁻¹ := aux_eq_lem_10608 hW v h
  have aux_sym_6589 : ¬aux_sym_223 ε S v := by
    rintro ⟨N, aux_sym_6804, h1⟩
    have := aux_eq_lem_5175 hC hL hW hh hoff aux_sym_6804
    rw [h1, aux_sym_9872 (hC d).inv] at this
    omega
  have hright : ∀ n : ℕ, 0 < n → aux_decl_989 aux_decl_501 (aux_sym_310 ε v h) (aux_sym_310 ε v (h * aux_sym_160 S ^ n)) = 1 := by
    intro n hn
    have h1 := aux_eq_lem_5175 hC hL hW h_step_39001 h_step_24836 hn
    have h2 := aux_eq_lem_10671 (hC d).inv (aux_sym_310 ε v h)⁻¹ (aux_sym_310 ε (auxDef_106 ε v h) (aux_sym_160 S ^ n))
    rw [inv_inv, hinv, aux_eq_lem_6138 (hC d).inv] at *
    rw [aux_sym_754 hW]
    omega
  refine ⟨aux_sym_6589, ?_, fun n hn => ⟨aux_eq_lem_5175 hC hL hW hh hoff hn, hright n hn⟩, fun g => ?_,
    fun g hg h_step_3526 n w hw => ?_⟩
  · rintro ⟨N, aux_sym_6804, h1⟩
    have := aux_eq_lem_5175 hC hL hW h_step_39001 h_step_24836 aux_sym_6804
    rw [h1, aux_sym_9872 (hC d).inv] at this
    omega
  · have h_step_1538 : Function.Injective fun n : ℕ => aux_sym_310 ε v (aux_sym_160 S ^ n) := by
      intro a b e
      by_contra aux_sym_8036
      rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
      · exact aux_ne_lem_213 hW aux_sym_6589 hlt e.symm
      · exact aux_ne_lem_213 hW aux_sym_6589 hlt e
    have := eventually_filter_eq_lem_5 hN hB (fun n => aux_sym_310 ε v (aux_sym_160 S ^ n))
      (fun n => aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ n)) g) (aux_sym_310 ε v h)
      (Finset.univ.sup fun w => (aux_sym_1319 (aux_sym_310 ε w g)).length) h_step_1538
      (fun n hn => aux_eq_lem_5175 hC hL hW hh hoff hn)
      (fun n => Finset.le_sup (f := fun w => (aux_sym_1319 (aux_sym_310 ε w g)).length) (Finset.mem_univ _))
    filter_upwards [this] with n hn
    rwa [aux_sym_754 hW]
  · have eg : aux_sym_310 ε w (aux_sym_160 S ^ n * g) = aux_sym_310 ε w (aux_sym_160 S ^ n) * aux_sym_310 ε v g := by
      rw [aux_sym_754 hW, hw]
    have aux_sym_8600 : aux_sym_310 ε w (aux_sym_160 S ^ n * h) = aux_sym_310 ε w (aux_sym_160 S ^ n) * aux_sym_310 ε v h := by
      rw [aux_sym_754 hW, hw]
    have hQ : (aux_sym_310 ε w (aux_sym_160 S ^ n))⁻¹ = aux_sym_310 ε v (aux_sym_160 S ^ (-n)) := by
      rw [← hw, zpow_neg]
      exact (aux_eq_lem_10608 hW w _).symm
    have h_step_45800 := aux_eq_lem_11054 (W := aux_decl_501) (aux_sym_310 ε w (aux_sym_160 S ^ n))
      (aux_sym_310 ε w (aux_sym_160 S ^ n) * aux_sym_310 ε v g) (aux_sym_310 ε w (aux_sym_160 S ^ n) * aux_sym_310 ε v h)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at h_step_45800
    have hg' := aux_eq_lem_10671 (hC d).inv (aux_sym_310 ε w (aux_sym_160 S ^ n))⁻¹ (aux_sym_310 ε v g)
    have hh' := aux_eq_lem_10671 (hC d).inv (aux_sym_310 ε w (aux_sym_160 S ^ n))⁻¹ (aux_sym_310 ε v h)
    rw [inv_inv, hQ, aux_eq_zero_lem_1341 hC hL hW hg h_step_3526] at hg'
    rw [inv_inv, hQ, aux_eq_zero_lem_1341 hC hL hW hh hoff] at hh'
    rw [eg, aux_sym_8600]
    omega

end aux_sym_5167.aux_sym_7962.AuxNs102
