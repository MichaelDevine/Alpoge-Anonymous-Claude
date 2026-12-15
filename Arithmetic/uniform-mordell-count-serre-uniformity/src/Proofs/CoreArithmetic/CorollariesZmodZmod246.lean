module

public import Proofs.CoreArithmetic.CoreArithmeticNs3458AbsSumMem

@[expose] public section

namespace Corollaries

open Finset Real CoreArithmeticNs3458

private def zmodZmodDef_246 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) : ZMod p :=
  α * (u.1 : ZMod p) * (t.1 : ZMod p) + β * ((u.1 : ZMod p) * (t.2 : ZMod p) +
    (u.2 : ZMod p) * (t.1 : ZMod p)) + γ * (u.2 : ZMod p) * (t.2 : ZMod p)

private lemma core_arithmetic_eq_of_zmod_lem_4 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) :
    zmodZmodDef_246 α β γ u t = zmodZmodDef_246 α β γ t u := by
  unfold zmodZmodDef_246; ring

private def primeInjZmodDef {p : ℕ} [Fact p.Prime] (α β γ y : ZMod p) : ZMod p :=
  if β + γ * y = 0 then -β / γ else -(α + β * y) / (β + γ * y)

private lemma inj_prop_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) : Function.Injective (primeInjZmodDef α β γ) := by
  intro y y' h
  unfold primeInjZmodDef at h
  split_ifs at h with h1 h2 h2
  · have : γ * (y - y') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hγ
    · exact sub_eq_zero.mp h3
  · exfalso; apply hd
    rw [div_eq_div_iff hγ h2] at h
    linear_combination h
  · exfalso; apply hd
    rw [div_eq_div_iff h1 hγ] at h
    linear_combination -h
  · rw [div_eq_div_iff h1 h2] at h
    have : (α * γ - β ^ 2) * (y - y') = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hd
    · exact sub_eq_zero.mp h3

private lemma core_arithmetic_eq_of_prime_zmod_lem_2 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p}
    (hd : α * γ - β ^ 2 ≠ 0) {x₁ x₂ y₁ y₂ : ZMod p} (hx : x₁ ≠ 0) (hy : y₁ ≠ 0)
    (h : α * x₁ * y₁ + β * (x₁ * y₂ + x₂ * y₁) + γ * x₂ * y₂ = 0) :
    x₂ / x₁ = primeInjZmodDef α β γ (y₂ / y₁) := by
  have hx2 : x₂ = x₂ / x₁ * x₁ := (div_mul_cancel₀ x₂ hx).symm
  have hy2 : y₂ = y₂ / y₁ * y₁ := (div_mul_cancel₀ y₂ hy).symm
  generalize x₂ / x₁ = x at hx2 ⊢
  generalize y₂ / y₁ = y at hy2 ⊢
  subst hx2 hy2
  have E : α + β * x + β * y + γ * x * y = 0 := by
    have : x₁ * y₁ * (α + β * x + β * y + γ * x * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero hx hy)
    · exact h'
  unfold primeInjZmodDef
  split_ifs with hb
  · exfalso; apply hd
    have h1 : α + β * y = 0 := by linear_combination E - x * hb
    linear_combination γ * h1 - β * hb
  · rw [eq_div_iff hb]; linear_combination E

private lemma abs_eq_zero_of_prime_zmod_lem_4 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  set MatrixLinearNs2108 := Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M
  have h_ne_zero_hyp_872 : #MatrixLinearNs2108 = (2 * N + 1) * (2 * M + 1) := by
    rw [card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : {z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} ⊆
      ({((0 : ℤ), (0 : ℤ))} ×ˢ MatrixLinearNs2108) ∪
        ({u ∈ MatrixLinearNs2108 | u.1 = 0} ×ˢ {t ∈ MatrixLinearNs2108 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) := by
    rintro ⟨⟨u₁, tensorLiouvilleDef_56⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [MatrixLinearNs2108, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨⟨hu1, h_lt_hyp_1928⟩, hu2, h_mem_hyp_2058⟩, ht⟩, h1, h2⟩ := hz
    subst h1
    simp only [MatrixLinearNs2108, mem_union, mem_product, mem_singleton, mem_filter, mem_Icc, Prod.mk.injEq]
    by_cases hu : tensorLiouvilleDef_56 = 0
    · exact Or.inl ⟨by simp [hu], ht⟩
    · right
      have coeff_ne_zero_of_val_lem : (tensorLiouvilleDef_56 : ZMod p) ≠ 0 :=
        zmod_ne_zero_of_abs_lem hu (by have := abs_le.mpr ⟨hu2, h_mem_hyp_2058⟩; omega)
      simp only [zmodZmodDef_246, Int.cast_zero] at h2
      have h3 : (tensorLiouvilleDef_56 : ZMod p) * (β * t₁ + γ * t₂) = 0 := by linear_combination h2
      exact ⟨⟨⟨⟨hu1, h_lt_hyp_1928⟩, hu2, h_mem_hyp_2058⟩, trivial⟩, ht, (mul_eq_zero.mp h3).resolve_left coeff_ne_zero_of_val_lem⟩
  have hA : #{u ∈ MatrixLinearNs2108 | u.1 = 0} ≤ 2 * M + 1 := by
    have := card_le_card_of_injOn (s := {u ∈ MatrixLinearNs2108 | u.1 = 0}) Prod.snd
      (t := Icc (-(M : ℤ)) M) (by
        intro u hu
        simp only [MatrixLinearNs2108, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.2) (by
        rintro ⟨u₁, tensorLiouvilleDef_56⟩ hu ⟨w₁, w₂⟩ hw (h : tensorLiouvilleDef_56 = w₂)
        simp only [MatrixLinearNs2108, coe_filter, Set.mem_ofPred_eq] at hu hw
        rw [hu.2, hw.2, h])
    rw [Int.card_Icc] at this; omega
  have hB : #{t ∈ MatrixLinearNs2108 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0} ≤ 2 * N + 1 := by
    have := card_le_card_of_injOn (s := {t ∈ MatrixLinearNs2108 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})
      Prod.fst (t := Icc (-(N : ℤ)) N) (by
        intro u hu
        simp only [MatrixLinearNs2108, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.1) (by
        rintro ⟨u₁, tensorLiouvilleDef_56⟩ hu ⟨w₁, w₂⟩ hw (h : u₁ = w₁)
        simp only [MatrixLinearNs2108, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hu hw
        subst h
        by_contra coeff_ne_zero_of_val_lem
        have hne' : tensorLiouvilleDef_56 - w₂ ≠ 0 := fun h' => coeff_ne_zero_of_val_lem (by rw [sub_eq_zero.mp h'])
        have hc := zmod_ne_zero_of_abs_lem (p := p) hne' (by
          have := abs_le.mpr (⟨by omega, by omega⟩ : -(2 * (M : ℤ)) ≤ tensorLiouvilleDef_56 - w₂ ∧ tensorLiouvilleDef_56 - w₂ ≤ 2 * M)
          omega)
        apply hc
        have h3 : γ * ((tensorLiouvilleDef_56 - w₂ : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination hu.2 - hw.2
        exact (mul_eq_zero.mp h3).resolve_left hγ)
    rw [Int.card_Icc] at this; omega
  calc #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0}
      ≤ #(({((0 : ℤ), (0 : ℤ))} ×ˢ MatrixLinearNs2108) ∪
        ({u ∈ MatrixLinearNs2108 | u.1 = 0} ×ˢ {t ∈ MatrixLinearNs2108 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})) :=
        card_le_card hsub
    _ ≤ #({((0 : ℤ), (0 : ℤ))} ×ˢ MatrixLinearNs2108) +
        #({u ∈ MatrixLinearNs2108 | u.1 = 0} ×ˢ {t ∈ MatrixLinearNs2108 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) :=
        card_union_le _ _
    _ ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
        rw [card_product, card_singleton, one_mul, h_ne_zero_hyp_872, card_product]
        have := Nat.mul_le_mul hA hB
        nlinarith

private lemma abs_eq_zero_of_prime_zmod_lem_2 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.2.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ ?_) (abs_eq_zero_of_prime_zmod_lem_4 p α β γ hγ N M hMp)
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.1, by rw [core_arithmetic_eq_of_zmod_lem_4]; exact hz.2.2⟩
  · intro z _ w _ h
    exact Prod.swap_injective h

private lemma abs_zmod_ne_zero_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (N M : ℕ) (h_lt_hyp_628 : N < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} ≤
    #{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} := by
  set S := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M
  set σ : ℤ × ℤ → ZMod p := fun u => (u.2 : ZMod p) / (u.1 : ZMod p) with hσ
  have hsub : {z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} ⊆
      {z ∈ S ×ˢ S | σ z.1 = primeInjZmodDef α β γ (σ z.2)} := by
    rintro ⟨⟨u₁, tensorLiouvilleDef_56⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hu1, hu2⟩, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩, h1, h2, h3⟩ := hz
    simp only [S, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hu1, h1⟩, hu2⟩, ⟨core_arithmetic_eq_lem_1284, h2⟩, polynomial_rings_eq_lem_2624⟩, ?_⟩
    have hx : (u₁ : ZMod p) ≠ 0 :=
      zmod_ne_zero_of_abs_lem h1 (by have := abs_le.mpr hu1; omega)
    have hy : (t₁ : ZMod p) ≠ 0 :=
      zmod_ne_zero_of_abs_lem h2 (by have := abs_le.mpr core_arithmetic_eq_lem_1284; omega)
    exact core_arithmetic_eq_of_prime_zmod_lem_2 hd hx hy h3
  have h2 := abs_le_lem_522 S S σ (fun t => primeInjZmodDef α β γ (σ t))
  have h3 : #{z ∈ S ×ˢ S | primeInjZmodDef α β γ (σ z.1) = primeInjZmodDef α β γ (σ z.2)} =
      #{z ∈ S ×ˢ S | σ z.1 = σ z.2} := by
    congr 1
    exact filter_congr fun z _ => (inj_prop_of_prime_zmod_lem hγ hd).eq_iff
  have h4 := card_le_card hsub
  change _ ≤ #{z ∈ S ×ˢ S | σ z.1 = σ z.2}
  omega

private lemma combinatorics_graph_le_lem_1326 (a b P : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (h_le_hyp_8214 : 4 * b < P) :
    2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) + 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) +
      (4 * (2 * a) * (2 * b) / P + 1) *
        (8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2) ≤
      10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hP : 0 < P := by linarith
  have h_lt_hyp_1894 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hale : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h_step_hyp_28420 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have prop_fld_1970 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab (by linarith)
  have h_log_lt_hyp_6 : 0 ≤ log a := log_nonneg ha
  have h_log_eq_hyp_6 : log (2 * a) = log 2 + log a := log_mul two_ne_zero (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have h_log_eq_hyp_10 : 0 < log 2 := log_pos one_lt_two
  have h_le_hyp_4022 : 0 ≤ 1 + log (2 * a) := by rw [h_log_eq_hyp_6]; linarith
  have val_fld_5668 : 1 + log (2 * a) ≤ 2 * (1 + log a) := by rw [h_log_eq_hyp_6]; linarith
  have hL2 : (1 + log (2 * a)) ^ 2 ≤ 4 * (1 + log a) ^ 2 := by
    have := pow_le_pow_left₀ h_le_hyp_4022 val_fld_5668 2
    linarith [show (2 * (1 + log a)) ^ 2 = 4 * (1 + log a) ^ 2 by ring]
  have h_le_hyp_12394 : 1 ≤ (1 + log a) ^ 2 := one_le_pow₀ (by linarith)
  have hY : a * b ≤ a * b * (1 + log a) ^ 2 := le_mul_of_one_le_right (by linarith) h_le_hyp_12394
  have h_step_hyp_56512 : a * b * (1 + log (2 * a)) ^ 2 ≤ a * b * (4 * (1 + log a) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have e1 : 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) = 32 * (a * b) + 8 * a + 8 * b + 2 := by
    ring
  have e2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 =
      32 * (a * b * (1 + log (2 * a)) ^ 2) + 16 * (a * a) + 8 * a + 1 := by ring
  have t2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 ≤
      153 * (a * b * (1 + log a) ^ 2) := by
    rw [e2]; nlinarith
  have hX : 0 ≤ a * b / P := by positivity
  have h_eq_hyp_3972 : 4 * (2 * a) * (2 * b) / P = 16 * (a * b / P) := by ring
  have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 16 * (a * b / P) + 1)
  have hXY : 0 ≤ a * b / P * (a * b * (1 + log a) ^ 2) := by positivity
  rw [h_eq_hyp_3972, e1]
  have matrix_linear_eq_lem_9940 : 10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 =
      10 ^ 5 * (a * b * (1 + log a) ^ 2) + 10 ^ 5 * (a * b / P * (a * b * (1 + log a) ^ 2)) := by
    ring
  have matrix_linear_eq_lem_662 : (16 * (a * b / P) + 1) * (153 * (a * b * (1 + log a) ^ 2)) =
      2448 * (a * b / P * (a * b * (1 + log a) ^ 2)) + 153 * (a * b * (1 + log a) ^ 2) := by ring
  rw [matrix_linear_eq_lem_9940]
  linarith

private lemma abs_eq_zero_of_prime_zmod_lem (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (h_eq_hyp_7758 : 4 * B < p) :
    (#{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ))
        ×ˢ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        zmodZmodDef_246 α β γ z.1 z.2 = 0} : ℝ) ≤
      10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2 := by
  set MatrixLinearNs2108 := Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
    Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  have hsplit : {z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | zmodZmodDef_246 α β γ z.1 z.2 = 0} ⊆
      ({z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} ∪
        {z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.2.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0}) ∪
        {z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    by_cases h1 : z.1.1 = 0
    · exact Or.inl (Or.inl ⟨hz.1, h1, hz.2⟩)
    by_cases h2 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz.1, h2, hz.2⟩)
    exact Or.inr ⟨hz.1, h1, h2, hz.2⟩
  have hcard := (card_le_card hsplit).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h_step_hyp_15192 := abs_eq_zero_of_prime_zmod_lem_4 p α β γ hγ (2 * A) (2 * B) (by omega)
  have h_le_hyp_15198 := abs_eq_zero_of_prime_zmod_lem_2 p α β γ hγ (2 * A) (2 * B) (by omega)
  have h_step_hyp_33864 := abs_zmod_ne_zero_of_prime_lem_2 p α β γ hγ hd (2 * A) (2 * B) (by omega)
  have hE := abs_zmod_ne_zero_of_prime_lem p (2 * A) (2 * B) (by omega)
  have coreArithmeticDef_2748 : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
  have artinGaloisDef_92 : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
  have h_abs_ne_zero_hyp_4 : (#{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} : ℝ) ≤
      (4 * (2 * (A : ℝ)) * (2 * (B : ℝ)) / p + 1) *
        (8 * (2 * (A : ℝ) * (2 * (B : ℝ)) * (1 + log (2 * (A : ℝ))) ^ 2) +
          (2 * (2 * (A : ℝ)) + 1) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_step_hyp_33864 |>.trans hE
    rw [coreArithmeticDef_2748, artinGaloisDef_92] at this
    exact this
  have h_abs_eq_zero_hyp_2 : (#{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_step_hyp_15192
    push_cast at this ⊢
    exact this
  have h_abs_eq_zero_hyp : (#{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.2.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_le_hyp_15198
    push_cast at this ⊢
    exact this
  have h_card_le_hyp_260 : (#{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | zmodZmodDef_246 α β γ z.1 z.2 = 0} : ℝ) ≤
      #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} +
      #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.2.1 = 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} +
      #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodZmodDef_246 α β γ z.1 z.2 = 0} := by
    exact_mod_cast hcard
  have := combinatorics_graph_le_lem_1326 A B p (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast h_eq_hyp_7758)
  linarith

private lemma zmod_eq_lem_434 {p : ℕ} (x y : ZMod p) :
    (![x, y] : Fin 2 → ZMod p) = x • ![1, 0] + y • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma core_arithmetic_eq_of_zmod_lem_18 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y : ZMod p) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have matrix_linear_le_lem_250 : ∀ v w, Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar]; ring
  rw [zmod_eq_lem_434, matrix_linear_le_lem_250, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

private lemma core_arithmetic_eq_of_zmod_lem_122 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y x' y' : ZMod p) :
    QuadraticMap.polar Q ![x, y] ![x', y'] = 2 * Q ![1, 0] * x * x' +
      QuadraticMap.polar Q ![1, 0] ![0, 1] * (x * y' + y * x') + 2 * Q ![0, 1] * y * y' := by
  rw [zmod_eq_lem_434 x y, zmod_eq_lem_434 x' y']
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    smul_eq_mul, nsmul_eq_mul]
  rw [QuadraticMap.polar_comm (⇑Q) ![0, 1] ![1, 0]]
  push_cast; ring

private lemma core_arithmetic_ne_zero_of_prime_zmod_lem {p : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (hnd : ∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) (hc : Q ![0, 1] ≠ 0)
    (schemes_curves_ne_zero_lem_44 : (2 : ZMod p) ≠ 0) :
    2 * Q ![1, 0] * (2 * Q ![0, 1]) - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  intro hdisc
  have core_arithmetic_eq_lem_15176 := hnd ![2 * Q ![0, 1], -QuadraticMap.polar Q ![1, 0] ![0, 1]] (fun u => by
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, core_arithmetic_eq_of_zmod_lem_122]
    linear_combination (u 0) * hdisc)
  have h0 := congrFun core_arithmetic_eq_lem_15176 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact mul_ne_zero schemes_curves_ne_zero_lem_44 hc h0

theorem zmod_ne_zero_lem_136 : IsPrimeCardZmodNeZeroPred := by
  intro p _ Q A B s hnd hc hA hAB h_eq_hyp_7758
  have schemes_curves_ne_zero_lem_44 : (2 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_of_abs_lem (p := p) (x := 2) two_ne_zero
      (by rw [abs_two]; exact_mod_cast (by omega : 2 < p))
    simpa using this
  have hγ : 2 * Q ![0, 1] ≠ 0 := mul_ne_zero schemes_curves_ne_zero_lem_44 hc
  have hd := core_arithmetic_ne_zero_of_prime_zmod_lem Q hnd hc schemes_curves_ne_zero_lem_44
  set MatrixLinearNs2108 := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B with h_step_hyp_648
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := abs_le_lem_522 MatrixLinearNs2108 MatrixLinearNs2108
    (fun v : ℤ × ℤ => Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
    (fun v : ℤ × ℤ => ((s : ℤ) : ZMod p) * Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
  have h_eq_hyp_8490 : #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | ((s : ℤ) : ZMod p) * Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} =
      #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    congr 1
    exact filter_congr fun z _ => mul_right_inj' hs
  have h2 : #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) ×ˢ
          (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        zmodZmodDef_246 (2 * Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (2 * Q ![0, 1])
          z.1 z.2 = 0} := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2))) ?_ ?_
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ hz
      simp only [MatrixLinearNs2108, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, core_arithmetic_eq_lem_23628⟩, h7, h_dvd_hyp_98⟩, h⟩ := hz
      push_cast
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        by omega⟩, ?_⟩
      rw [core_arithmetic_eq_of_zmod_lem_18 Q (v₁ : ZMod p) v₂, core_arithmetic_eq_of_zmod_lem_18 Q (w₁ : ZMod p) w₂] at h
      simp only [zmodZmodDef_246]
      push_cast
      linear_combination 2 * h
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ _ ⟨⟨v₁', v₂'⟩, ⟨w₁', w₂'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      omega
  have h3 := abs_eq_zero_of_prime_zmod_lem p _ _ _ hγ hd A B hA hAB h_eq_hyp_7758
  have h4 : #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ MatrixLinearNs2108 ×ˢ MatrixLinearNs2108 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    rw [h_eq_hyp_8490] at h1; omega
  exact (Nat.cast_le.mpr (h4.trans h2)).trans h3

end Corollaries
