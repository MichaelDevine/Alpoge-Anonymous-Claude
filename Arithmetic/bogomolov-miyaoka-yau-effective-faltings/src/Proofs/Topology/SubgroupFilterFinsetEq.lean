import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102.SubgroupFilterNs
open aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma aux_eq_lem_9116 (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma aux_eq_lem_2196 (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma aux_eq_lem_14782 (v : V) : auxDef_106 ε v 1 = v := (hW d V ε v).2.1

lemma aux_eq_lem_5705 (v : V) : aux_sym_310 ε v 1 = 1 := (hW d V ε v).2.2.1

lemma aux_eq_lem_2851 (v : V) (g : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (aux_sym_310 ε v g) = auxDef_106 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma eq_of_card_lem_32 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [aux_eq_lem_14782 hW ε]
  | succ k ih => rw [pow_succ, aux_eq_lem_9116 hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma eq_of_card_lem_8 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (g ^ m)⁻¹ = v := by
  have h := aux_eq_lem_9116 hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, aux_eq_lem_14782 hW ε, eq_of_card_lem_32 hW ε m hm] at h
  exact h.symm

lemma aux_eq_lem_12297 (u : V) (z x y w : Order.aux_sym_348 (d + 2)) (hz : auxDef_106 ε u z = u)
    (h : aux_sym_310 ε u x = aux_sym_310 ε u y) : aux_sym_310 ε u (z * x * w) = aux_sym_310 ε u (z * y * w) := by
  have he : auxDef_106 ε u x = auxDef_106 ε u y := by
    rw [← aux_eq_lem_2851 hW ε u x, h, aux_eq_lem_2851 hW ε u y]
  rw [mul_assoc, mul_assoc, aux_eq_lem_2196 hW ε u z (x * w), aux_eq_lem_2196 hW ε u z (y * w), hz,
    aux_eq_lem_2196 hW ε u x, aux_eq_lem_2196 hW ε u y, h, he]

end Walk

lemma aux_sym_5626 (S : Finset (Fin (d + 2))) : aux_sym_160 S ∈ aux_sym_60 S := by
  unfold aux_sym_160 aux_sym_133 aux_sym_60
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section h_step_40742

variable (hC : finsetDef_7)
include hC

lemma aux_ne_lem_187 (a b : Order.aux_sym_348 (d + 2)) (h : aux_decl_989 aux_decl_501 a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : aux_decl_501 (1 : Order.aux_sym_348 (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [aux_decl_989, h1] at h
  · subst hb
    simp only [aux_decl_989, mul_one, h1, (hC d).inv] at h
    omega

end h_step_40742

section h_step_48938

variable (hC : finsetDef_7)
include hC

lemma aux_eq_zero_lem_758 : aux_decl_501 (1 : Order.aux_sym_348 (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma aux_eq_lem_602 (a b : Order.aux_sym_348 (d + 2)) : aux_decl_989 aux_decl_501 a b = -aux_decl_989 aux_decl_501 b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold aux_decl_989
  linarith

lemma aux_eq_zero_lem_248 (a : Order.aux_sym_348 (d + 2)) : aux_decl_989 aux_decl_501 a a = 0 := by
  unfold aux_decl_989
  rw [inv_mul_cancel, aux_eq_zero_lem_758 hC]
  ring

lemma aux_sym_9872 (b : Order.aux_sym_348 (d + 2)) : aux_decl_989 aux_decl_501 1 b = 0 := by
  unfold aux_decl_989
  rw [inv_one, one_mul, aux_eq_zero_lem_758 hC]
  ring

lemma aux_sym_4227 (a : Order.aux_sym_348 (d + 2)) : aux_decl_989 aux_decl_501 a 1 = 0 := by
  rw [aux_eq_lem_602 hC, aux_sym_9872 hC, neg_zero]

lemma aux_sym_11022 (a b : Order.aux_sym_348 (d + 2)) :
    aux_decl_989 aux_decl_501 a b ≤ 1 ∧ -1 ≤ aux_decl_989 aux_decl_501 a b := by
  by_cases ha : a = 1
  · subst ha; rw [aux_sym_9872 hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [aux_sym_4227 hC]; omega
  by_cases hab : a = b
  · subst hab; rw [aux_eq_zero_lem_248 hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma aux_eq_lem_11054 (x y z : Order.aux_sym_348 (d + 2)) :
    aux_decl_989 aux_decl_501 x y + aux_decl_989 aux_decl_501 y z = aux_decl_989 aux_decl_501 x z + aux_decl_989 aux_decl_501 (x⁻¹ * y) (x⁻¹ * z) := by
  unfold aux_decl_989
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma aux_eq_lem_8201 {x y z : Order.aux_sym_348 (d + 2)} (h₁ : aux_decl_989 aux_decl_501 x y = 1)
    (h₂ : aux_decl_989 aux_decl_501 y z = 1) : aux_decl_989 aux_decl_501 x z = 1 := by
  have h := aux_eq_lem_11054 x y z
  have b₁ := aux_sym_11022 hC x z
  have b₂ := aux_sym_11022 hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end h_step_48938

section Boundary

variable (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma aux_eq_lem_8487 (u : V) (x : Order.aux_sym_348 (d + 2)) (h : auxDef_106 ε u x = u) :
    auxDef_106 ε u x⁻¹ = u := by
  have := aux_eq_lem_9116 hW ε u x x⁻¹
  rw [mul_inv_cancel, aux_eq_lem_14782 hW ε, h] at this
  exact this.symm

lemma of_finset_lem_84 (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.aux_sym_348 (d + 2))
    (hz : auxDef_106 ε u (aux_sym_160 S ^ j) = u) (hy : aux_sym_10349 ε S u y) : aux_sym_10349 ε S u (aux_sym_160 S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := aux_eq_lem_8487 hW ε u _ hz
  have := aux_eq_lem_12297 hW ε u (aux_sym_160 S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma of_finset_card_lem_14 {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.aux_sym_348 (d + 2)) (hy : aux_sym_10349 ε S u y) : aux_sym_10349 ε S u (y * aux_sym_160 S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : auxDef_106 ε u (y * aux_sym_160 S ^ m) = auxDef_106 ε u (aux_sym_160 S ^ n) := by
    rw [← aux_eq_lem_2851 hW ε u, hn, aux_eq_lem_2851 hW ε u]
  have hsplit : aux_sym_160 S ^ n = aux_sym_160 S ^ (n - m) * aux_sym_160 S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, aux_eq_lem_2196 hW ε, aux_eq_lem_2196 hW ε] at hn
  rw [hsplit, aux_eq_lem_9116 hW ε, aux_eq_lem_9116 hW ε, eq_of_card_lem_32 hW ε m hm,
    eq_of_card_lem_32 hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma eq_of_finset_card_lem_9 (hC : finsetDef_7) (hW : cardDef_3) (h_step_24630 : AuxNs423)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.aux_sym_348 (d + 2)) (hr : r ∈ aux_sym_60 S) :
    aux_sym_310 ε u ((aux_sym_160 S ^ m)⁻¹ * r * aux_sym_160 S ^ m) = aux_sym_310 ε u r ∨
      aux_decl_989 aux_decl_501 (aux_sym_310 ε u r) (aux_sym_310 ε u ((aux_sym_160 S ^ m)⁻¹ * r * aux_sym_160 S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : auxDef_106 ε u (aux_sym_160 S ^ m) = u := eq_of_card_lem_32 hW ε m hm u _
  have h_step_50964 : auxDef_106 ε u (aux_sym_160 S ^ m)⁻¹ = u := eq_of_card_lem_8 hW ε m hm u _
  have h_step_13127 : aux_sym_160 S ∈ aux_sym_60 S := aux_sym_5626 S
  have h_step_19773 : ∀ k : ℕ, aux_sym_160 S ^ k ∈ aux_sym_60 S := fun k => pow_mem h_step_13127 k
  by_cases hoff : aux_sym_10349 ε S u r
  swap
  · left
    simp only [aux_sym_10349, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [aux_eq_lem_12297 hW ε u _ _ _ _ h_step_50964 hn]
    have : (aux_sym_160 S ^ m)⁻¹ * aux_sym_160 S ^ n * aux_sym_160 S ^ m = aux_sym_160 S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have h_step_34739 : auxDef_106 ε u (aux_sym_160 S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have h_step_17753 : ∀ y, aux_sym_10349 ε S u y → aux_sym_10349 ε S u (aux_sym_160 S ^ m * y) := fun y hy => by
    have := of_finset_lem_84 hW ε S u (m : ℤ) y h_step_34739 hy
    rwa [zpow_natCast] at this
  have h_step_433 : aux_sym_10349 ε S u (r * aux_sym_160 S ^ m) := of_finset_card_lem_14 hW ε hm S u r hoff
  have h_step_25556 : ∀ k : ℕ, aux_sym_10349 ε S u (aux_sym_160 S ^ (m * k) * r) ∧ aux_sym_160 S ^ (m * k) * r ∈ aux_sym_60 S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨h_step_17753 _ ih.1, mul_mem (h_step_19773 m) ih.2⟩
  have hchain := (h_step_24630 d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ aux_sym_60 S → aux_sym_10349 ε S u g → h ∈ aux_sym_60 S → aux_sym_10349 ε S u h → ∀ n : ℤ,
      auxDef_106 ε u (aux_sym_160 S ^ n) = u → aux_decl_989 aux_decl_501 (aux_sym_310 ε u (aux_sym_160 S ^ n * g))
        (aux_sym_310 ε u (aux_sym_160 S ^ n * h)) = aux_decl_989 aux_decl_501 (aux_sym_310 ε u g) (aux_sym_310 ε u h) :=
    fun g h hg h_step_41157 hh h_step_35954 n hn => ((h_step_24630 d V ε S u).2 h hh h_step_35954).2.2.2.2 g hg h_step_41157 n u hn
  have aux_sym_5406 : ∀ k : ℕ, aux_sym_160 S ^ (m * (k + 1)) * r = aux_sym_160 S ^ (m : ℤ) * (aux_sym_160 S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have aux_sym_5024 : ∀ k : ℕ, aux_decl_989 aux_decl_501 (aux_sym_310 ε u (aux_sym_160 S ^ (m * k) * r))
      (aux_sym_310 ε u (aux_sym_160 S ^ (m * (k + 1)) * r)) = aux_decl_989 aux_decl_501 (aux_sym_310 ε u r) (aux_sym_310 ε u (aux_sym_160 S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [aux_sym_5406 k, aux_sym_5406 (k + 1), hconj _ _ (h_step_25556 k).2 (h_step_25556 k).1 (h_step_25556 (k + 1)).2 (h_step_25556 (k + 1)).1 _ h_step_34739, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have h_step_54295 := hN (m * (N + 1)) (by nlinarith)
  have hr1 : aux_sym_310 ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, aux_eq_lem_5705 hW ε] at this
  have h_step_11451 : aux_sym_310 ε u (aux_sym_160 S ^ m * r) ≠ 1 := by
    have := h_step_17753 r hoff 0
    rwa [zpow_zero, aux_eq_lem_5705 hW ε] at this
  have h_step_14939 : aux_decl_989 aux_decl_501 (aux_sym_310 ε u (aux_sym_160 S ^ m * r)) (aux_sym_310 ε u r) = 1 := by
    rcases (aux_sym_11022 hC (aux_sym_310 ε u r) (aux_sym_310 ε u (aux_sym_160 S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : aux_decl_989 aux_decl_501 (aux_sym_310 ε u r) (aux_sym_310 ε u (aux_sym_160 S ^ m * r)) = 1
    · exfalso
      have aux_sym_3246 : ∀ k : ℕ, aux_decl_989 aux_decl_501 (aux_sym_310 ε u r) (aux_sym_310 ε u (aux_sym_160 S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact aux_eq_lem_8201 hC ih ((aux_sym_5024 (k + 1)).trans hs1)
      have := aux_sym_3246 N
      rw [aux_eq_lem_602 hC, h_step_54295] at this
      omega
    by_cases hs0 : aux_decl_989 aux_decl_501 (aux_sym_310 ε u r) (aux_sym_310 ε u (aux_sym_160 S ^ m * r)) = 0
    · exfalso
      have heq : aux_sym_310 ε u r = aux_sym_310 ε u (aux_sym_160 S ^ m * r) := by
        by_contra aux_sym_8036
        rcases (hC d).unit _ _ hr1 h_step_11451 aux_sym_8036 with h | h <;> omega
      have aux_sym_3246 : ∀ k : ℕ, aux_sym_310 ε u (aux_sym_160 S ^ (m * k) * r) = aux_sym_310 ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := aux_eq_lem_12297 hW ε u (aux_sym_160 S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [aux_sym_3246, aux_eq_zero_lem_248 hC] at h_step_54295
      omega
    rw [aux_eq_lem_602 hC]
    omega
  have h_step_17912 := (hchain.2.2.1 m hm0).2
  have h_step_11660 := aux_eq_lem_8201 hC h_step_14939 h_step_17912
  have hfin := hconj (aux_sym_160 S ^ m * r) (r * aux_sym_160 S ^ m) (mul_mem (h_step_19773 m) hr) (h_step_17753 r hoff)
    (mul_mem hr (h_step_19773 m)) h_step_433 (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact h_step_50964)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact h_step_11660

end aux_sym_5167.aux_sym_7962.AuxNs102.SubgroupFilterNs
