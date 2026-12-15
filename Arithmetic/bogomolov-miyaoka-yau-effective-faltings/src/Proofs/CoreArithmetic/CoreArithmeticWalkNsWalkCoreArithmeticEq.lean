import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.CoreArithmeticWalkNs
open Arithmetic2.MilnorWood.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma core_arithmetic_eq_lem_14152 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma core_arithmetic_eq_lem_3216 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma core_arithmetic_eq_lem_22938 (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hW d V ε v).2.1

lemma core_arithmetic_eq_lem_8886 (v : V) : derivDef_8 ε v 1 = 1 := (hW d V ε v).2.2.1

lemma card_dvd_lem_6 (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (derivDef_8 ε v g) = combinatoricsGraphDef_16 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma core_arithmetic_eq_of_card_lem_18 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [core_arithmetic_eq_lem_22938 hW ε]
  | succ k ih => rw [pow_succ, core_arithmetic_eq_lem_14152 hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma core_arithmetic_eq_of_card_lem_2 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (g ^ m)⁻¹ = v := by
  have h := core_arithmetic_eq_lem_14152 hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, core_arithmetic_eq_lem_22938 hW ε, core_arithmetic_eq_of_card_lem_18 hW ε m hm] at h
  exact h.symm

lemma core_arithmetic_eq_lem_19016 (u : V) (z x y w : Order.CoreArithmeticNs212 (d + 2)) (hz : combinatoricsGraphDef_16 ε u z = u)
    (h : derivDef_8 ε u x = derivDef_8 ε u y) : derivDef_8 ε u (z * x * w) = derivDef_8 ε u (z * y * w) := by
  have he : combinatoricsGraphDef_16 ε u x = combinatoricsGraphDef_16 ε u y := by
    rw [← card_dvd_lem_6 hW ε u x, h, card_dvd_lem_6 hW ε u y]
  rw [mul_assoc, mul_assoc, core_arithmetic_eq_lem_3216 hW ε u z (x * w), core_arithmetic_eq_lem_3216 hW ε u z (y * w), hz,
    core_arithmetic_eq_lem_3216 hW ε u x, core_arithmetic_eq_lem_3216 hW ε u y, h, he]

end Walk

lemma core_arithmetic_mem_lem_654 (S : Finset (Fin (d + 2))) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  unfold coreArithmeticDef_36 abs_sum_exists_of_deg_lem core_arithmetic_prop_lem_12
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section h_step_hyp_46158

variable (hC : IsCoreArithmeticEqPred12)
include hC

lemma core_arithmetic_ne_lem_174 (a b : Order.CoreArithmeticNs212 (d + 2)) (h : coreArithmeticDef_2784 coreArithmeticDef_330 a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : coreArithmeticDef_330 (1 : Order.CoreArithmeticNs212 (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [coreArithmeticDef_2784, h1] at h
  · subst hb
    simp only [coreArithmeticDef_2784, mul_one, h1, (hC d).inv] at h
    omega

end h_step_hyp_46158

section h_step_hyp_55266

variable (hC : IsCoreArithmeticEqPred12)
include hC

lemma core_arithmetic_eq_zero_lem_390 : coreArithmeticDef_330 (1 : Order.CoreArithmeticNs212 (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma core_arithmetic_eq_lem_810 (a b : Order.CoreArithmeticNs212 (d + 2)) : coreArithmeticDef_2784 coreArithmeticDef_330 a b = -coreArithmeticDef_2784 coreArithmeticDef_330 b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold coreArithmeticDef_2784
  linarith

lemma core_arithmetic_eq_zero_lem_124 (a : Order.CoreArithmeticNs212 (d + 2)) : coreArithmeticDef_2784 coreArithmeticDef_330 a a = 0 := by
  unfold coreArithmeticDef_2784
  rw [inv_mul_cancel, core_arithmetic_eq_zero_lem_390 hC]
  ring

lemma core_arithmetic_eq_zero_lem_970 (b : Order.CoreArithmeticNs212 (d + 2)) : coreArithmeticDef_2784 coreArithmeticDef_330 1 b = 0 := by
  unfold coreArithmeticDef_2784
  rw [inv_one, one_mul, core_arithmetic_eq_zero_lem_390 hC]
  ring

lemma core_arithmetic_eq_zero_lem_408 (a : Order.CoreArithmeticNs212 (d + 2)) : coreArithmeticDef_2784 coreArithmeticDef_330 a 1 = 0 := by
  rw [core_arithmetic_eq_lem_810 hC, core_arithmetic_eq_zero_lem_970 hC, neg_zero]

lemma core_arithmetic_le_lem_6838 (a b : Order.CoreArithmeticNs212 (d + 2)) :
    coreArithmeticDef_2784 coreArithmeticDef_330 a b ≤ 1 ∧ -1 ≤ coreArithmeticDef_2784 coreArithmeticDef_330 a b := by
  by_cases ha : a = 1
  · subst ha; rw [core_arithmetic_eq_zero_lem_970 hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [core_arithmetic_eq_zero_lem_408 hC]; omega
  by_cases hab : a = b
  · subst hab; rw [core_arithmetic_eq_zero_lem_124 hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma core_arithmetic_eq_lem_17116 (x y z : Order.CoreArithmeticNs212 (d + 2)) :
    coreArithmeticDef_2784 coreArithmeticDef_330 x y + coreArithmeticDef_2784 coreArithmeticDef_330 y z = coreArithmeticDef_2784 coreArithmeticDef_330 x z + coreArithmeticDef_2784 coreArithmeticDef_330 (x⁻¹ * y) (x⁻¹ * z) := by
  unfold coreArithmeticDef_2784
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma core_arithmetic_eq_lem_12690 {x y z : Order.CoreArithmeticNs212 (d + 2)} (h₁ : coreArithmeticDef_2784 coreArithmeticDef_330 x y = 1)
    (h₂ : coreArithmeticDef_2784 coreArithmeticDef_330 y z = 1) : coreArithmeticDef_2784 coreArithmeticDef_330 x z = 1 := by
  have h := core_arithmetic_eq_lem_17116 x y z
  have b₁ := core_arithmetic_le_lem_6838 hC x z
  have b₂ := core_arithmetic_le_lem_6838 hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end h_step_hyp_55266

section Boundary

variable (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma core_arithmetic_eq_lem_13220 (u : V) (x : Order.CoreArithmeticNs212 (d + 2)) (h : combinatoricsGraphDef_16 ε u x = u) :
    combinatoricsGraphDef_16 ε u x⁻¹ = u := by
  have := core_arithmetic_eq_lem_14152 hW ε u x x⁻¹
  rw [mul_inv_cancel, core_arithmetic_eq_lem_22938 hW ε, h] at this
  exact this.symm

lemma core_arithmetic_prop_lem_878 (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.CoreArithmeticNs212 (d + 2))
    (hz : combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ j) = u) (hy : MatrixLinearNs2764 ε S u y) : MatrixLinearNs2764 ε S u (coreArithmeticDef_36 S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := core_arithmetic_eq_lem_13220 hW ε u _ hz
  have := core_arithmetic_eq_lem_19016 hW ε u (coreArithmeticDef_36 S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma core_arithmetic_prop_of_card_lem_28 {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.CoreArithmeticNs212 (d + 2)) (hy : MatrixLinearNs2764 ε S u y) : MatrixLinearNs2764 ε S u (y * coreArithmeticDef_36 S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : combinatoricsGraphDef_16 ε u (y * coreArithmeticDef_36 S ^ m) = combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ n) := by
    rw [← card_dvd_lem_6 hW ε u, hn, card_dvd_lem_6 hW ε u]
  have hsplit : coreArithmeticDef_36 S ^ n = coreArithmeticDef_36 S ^ (n - m) * coreArithmeticDef_36 S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, core_arithmetic_eq_lem_3216 hW ε, core_arithmetic_eq_lem_3216 hW ε] at hn
  rw [hsplit, core_arithmetic_eq_lem_14152 hW ε, core_arithmetic_eq_lem_14152 hW ε, core_arithmetic_eq_of_card_lem_18 hW ε m hm,
    core_arithmetic_eq_of_card_lem_18 hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma core_arithmetic_eq_of_card_lem_22 (hC : IsCoreArithmeticEqPred12) (hW : IsCombinatoricsGraphMemPred) (h_card_hyp_78 : Chain2)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.CoreArithmeticNs212 (d + 2)) (hr : r ∈ core_arithmetic_prop_lem_12 S) :
    derivDef_8 ε u ((coreArithmeticDef_36 S ^ m)⁻¹ * r * coreArithmeticDef_36 S ^ m) = derivDef_8 ε u r ∨
      coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u r) (derivDef_8 ε u ((coreArithmeticDef_36 S ^ m)⁻¹ * r * coreArithmeticDef_36 S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ m) = u := core_arithmetic_eq_of_card_lem_18 hW ε m hm u _
  have h_step_hyp_57592 : combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ m)⁻¹ = u := core_arithmetic_eq_of_card_lem_2 hW ε m hm u _
  have h_mem_hyp_1054 : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := core_arithmetic_mem_lem_654 S
  have h_le_hyp_5492 : ∀ k : ℕ, coreArithmeticDef_36 S ^ k ∈ core_arithmetic_prop_lem_12 S := fun k => pow_mem h_mem_hyp_1054 k
  by_cases hoff : MatrixLinearNs2764 ε S u r
  swap
  · left
    simp only [MatrixLinearNs2764, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [core_arithmetic_eq_lem_19016 hW ε u _ _ _ _ h_step_hyp_57592 hn]
    have : (coreArithmeticDef_36 S ^ m)⁻¹ * coreArithmeticDef_36 S ^ n * coreArithmeticDef_36 S ^ m = coreArithmeticDef_36 S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have h_step_hyp_39308 : combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have h_step_hyp_20062 : ∀ y, MatrixLinearNs2764 ε S u y → MatrixLinearNs2764 ε S u (coreArithmeticDef_36 S ^ m * y) := fun y hy => by
    have := core_arithmetic_prop_lem_878 hW ε S u (m : ℤ) y h_step_hyp_39308 hy
    rwa [zpow_natCast] at this
  have h_step_hyp_544 : MatrixLinearNs2764 ε S u (r * coreArithmeticDef_36 S ^ m) := core_arithmetic_prop_of_card_lem_28 hW ε hm S u r hoff
  have h_step_hyp_28920 : ∀ k : ℕ, MatrixLinearNs2764 ε S u (coreArithmeticDef_36 S ^ (m * k) * r) ∧ coreArithmeticDef_36 S ^ (m * k) * r ∈ core_arithmetic_prop_lem_12 S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨h_step_hyp_20062 _ ih.1, mul_mem (h_le_hyp_5492 m) ih.2⟩
  have hchain := (h_card_hyp_78 d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ core_arithmetic_prop_lem_12 S → MatrixLinearNs2764 ε S u g → h ∈ core_arithmetic_prop_lem_12 S → MatrixLinearNs2764 ε S u h → ∀ n : ℤ,
      combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 S ^ n) = u → coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u (coreArithmeticDef_36 S ^ n * g))
        (derivDef_8 ε u (coreArithmeticDef_36 S ^ n * h)) = coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u g) (derivDef_8 ε u h) :=
    fun g h hg h_step_hyp_46588 hh h_le_hyp_10100 n hn => ((h_card_hyp_78 d V ε S u).2 h hh h_le_hyp_10100).2.2.2.2 g hg h_step_hyp_46588 n u hn
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, coreArithmeticDef_36 S ^ (m * (k + 1)) * r = coreArithmeticDef_36 S ^ (m : ℤ) * (coreArithmeticDef_36 S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have core_arithmetic_exists_lem_630 : ∀ k : ℕ, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u (coreArithmeticDef_36 S ^ (m * k) * r))
      (derivDef_8 ε u (coreArithmeticDef_36 S ^ (m * (k + 1)) * r)) = coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u r) (derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [deriv_coeff_nat_deg_le_lem_6 k, deriv_coeff_nat_deg_le_lem_6 (k + 1), hconj _ _ (h_step_hyp_28920 k).2 (h_step_hyp_28920 k).1 (h_step_hyp_28920 (k + 1)).2 (h_step_hyp_28920 (k + 1)).1 _ h_step_hyp_39308, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have h_norm_le_hyp_172 := hN (m * (N + 1)) (by nlinarith)
  have hr1 : derivDef_8 ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, core_arithmetic_eq_lem_8886 hW ε] at this
  have h_step_hyp_12986 : derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r) ≠ 1 := by
    have := h_step_hyp_20062 r hoff 0
    rwa [zpow_zero, core_arithmetic_eq_lem_8886 hW ε] at this
  have h_step_hyp_16948 : coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r)) (derivDef_8 ε u r) = 1 := by
    rcases (core_arithmetic_le_lem_6838 hC (derivDef_8 ε u r) (derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u r) (derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r)) = 1
    · exfalso
      have core_arithmetic_eq_lem_7230 : ∀ k : ℕ, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u r) (derivDef_8 ε u (coreArithmeticDef_36 S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact core_arithmetic_eq_lem_12690 hC ih ((core_arithmetic_exists_lem_630 (k + 1)).trans hs1)
      have := core_arithmetic_eq_lem_7230 N
      rw [core_arithmetic_eq_lem_810 hC, h_norm_le_hyp_172] at this
      omega
    by_cases hs0 : coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u r) (derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r)) = 0
    · exfalso
      have heq : derivDef_8 ε u r = derivDef_8 ε u (coreArithmeticDef_36 S ^ m * r) := by
        by_contra coeff_ne_zero_of_val_lem
        rcases (hC d).unit _ _ hr1 h_step_hyp_12986 coeff_ne_zero_of_val_lem with h | h <;> omega
      have core_arithmetic_eq_lem_7230 : ∀ k : ℕ, derivDef_8 ε u (coreArithmeticDef_36 S ^ (m * k) * r) = derivDef_8 ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := core_arithmetic_eq_lem_19016 hW ε u (coreArithmeticDef_36 S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [core_arithmetic_eq_lem_7230, core_arithmetic_eq_zero_lem_124 hC] at h_norm_le_hyp_172
      omega
    rw [core_arithmetic_eq_lem_810 hC]
    omega
  have h_mem_hyp_1448 := (hchain.2.2.1 m hm0).2
  have h_not_hyp_46 := core_arithmetic_eq_lem_12690 hC h_step_hyp_16948 h_mem_hyp_1448
  have hfin := hconj (coreArithmeticDef_36 S ^ m * r) (r * coreArithmeticDef_36 S ^ m) (mul_mem (h_le_hyp_5492 m) hr) (h_step_hyp_20062 r hoff)
    (mul_mem hr (h_le_hyp_5492 m)) h_step_hyp_544 (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact h_step_hyp_57592)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact h_not_hyp_46

end Arithmetic2.MilnorWood.CoreArithmeticNs52.CoreArithmeticWalkNs
