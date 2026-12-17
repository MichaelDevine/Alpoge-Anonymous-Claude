module

public import Proofs.ZMod.ZmodPrimeLogEq2

@[expose] public section

namespace AuxNs3019

open Finset Real AuxNs5925

private def zmodDef_265 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) : ZMod p :=
  α * (u.1 : ZMod p) * (t.1 : ZMod p) + β * ((u.1 : ZMod p) * (t.2 : ZMod p) +
    (u.2 : ZMod p) * (t.1 : ZMod p)) + γ * (u.2 : ZMod p) * (t.2 : ZMod p)

private lemma eq_of_zmod_lem_8 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) :
    zmodDef_265 α β γ u t = zmodDef_265 α β γ t u := by
  unfold zmodDef_265; ring

private def zmodPrimeDef_21 {p : ℕ} [Fact p.Prime] (α β γ y : ZMod p) : ZMod p :=
  if β + γ * y = 0 then -β / γ else -(α + β * y) / (β + γ * y)

private lemma injective_of_zmod_prime_lem {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) : Function.Injective (zmodPrimeDef_21 α β γ) := by
  intro y y' h
  unfold zmodPrimeDef_21 at h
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

private lemma eq_of_zmod_prime_lem_5 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p}
    (hd : α * γ - β ^ 2 ≠ 0) {x₁ x₂ y₁ y₂ : ZMod p} (hx : x₁ ≠ 0) (hy : y₁ ≠ 0)
    (h : α * x₁ * y₁ + β * (x₁ * y₂ + x₂ * y₁) + γ * x₂ * y₂ = 0) :
    x₂ / x₁ = zmodPrimeDef_21 α β γ (y₂ / y₁) := by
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
  unfold zmodPrimeDef_21
  split_ifs with hb
  · exfalso; apply hd
    have h1 : α + β * y = 0 := by linear_combination E - x * hb
    linear_combination γ * h1 - β * hb
  · rw [eq_div_iff hb]; linear_combination E

private lemma eq_zero_of_zmod_prime_lem_6 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  set aux_sym_8115 := Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M
  have h_step_24503 : #aux_sym_8115 = (2 * N + 1) * (2 * M + 1) := by
    rw [card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : {z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} ⊆
      ({((0 : ℤ), (0 : ℤ))} ×ˢ aux_sym_8115) ∪
        ({u ∈ aux_sym_8115 | u.1 = 0} ×ˢ {t ∈ aux_sym_8115 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) := by
    rintro ⟨⟨u₁, aux_sym_2424⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [aux_sym_8115, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨⟨hu1, h_step_46587⟩, hu2, h_step_26506⟩, ht⟩, h1, h2⟩ := hz
    subst h1
    simp only [aux_sym_8115, mem_union, mem_product, mem_singleton, mem_filter, mem_Icc, Prod.mk.injEq]
    by_cases hu : aux_sym_2424 = 0
    · exact Or.inl ⟨by simp [hu], ht⟩
    · right
      have aux_sym_8036 : (aux_sym_2424 : ZMod p) ≠ 0 :=
        zmod_ne_zero_lem_2 hu (by have := abs_le.mpr ⟨hu2, h_step_26506⟩; omega)
      simp only [zmodDef_265, Int.cast_zero] at h2
      have h3 : (aux_sym_2424 : ZMod p) * (β * t₁ + γ * t₂) = 0 := by linear_combination h2
      exact ⟨⟨⟨⟨hu1, h_step_46587⟩, hu2, h_step_26506⟩, trivial⟩, ht, (mul_eq_zero.mp h3).resolve_left aux_sym_8036⟩
  have hA : #{u ∈ aux_sym_8115 | u.1 = 0} ≤ 2 * M + 1 := by
    have := card_le_card_of_injOn (s := {u ∈ aux_sym_8115 | u.1 = 0}) Prod.snd
      (t := Icc (-(M : ℤ)) M) (by
        intro u hu
        simp only [aux_sym_8115, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.2) (by
        rintro ⟨u₁, aux_sym_2424⟩ hu ⟨w₁, w₂⟩ hw (h : aux_sym_2424 = w₂)
        simp only [aux_sym_8115, coe_filter, Set.mem_ofPred_eq] at hu hw
        rw [hu.2, hw.2, h])
    rw [Int.card_Icc] at this; omega
  have hB : #{t ∈ aux_sym_8115 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0} ≤ 2 * N + 1 := by
    have := card_le_card_of_injOn (s := {t ∈ aux_sym_8115 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})
      Prod.fst (t := Icc (-(N : ℤ)) N) (by
        intro u hu
        simp only [aux_sym_8115, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.1) (by
        rintro ⟨u₁, aux_sym_2424⟩ hu ⟨w₁, w₂⟩ hw (h : u₁ = w₁)
        simp only [aux_sym_8115, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hu hw
        subst h
        by_contra aux_sym_8036
        have hne' : aux_sym_2424 - w₂ ≠ 0 := fun h' => aux_sym_8036 (by rw [sub_eq_zero.mp h'])
        have hc := zmod_ne_zero_lem_2 (p := p) hne' (by
          have := abs_le.mpr (⟨by omega, by omega⟩ : -(2 * (M : ℤ)) ≤ aux_sym_2424 - w₂ ∧ aux_sym_2424 - w₂ ≤ 2 * M)
          omega)
        apply hc
        have h3 : γ * ((aux_sym_2424 - w₂ : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination hu.2 - hw.2
        exact (mul_eq_zero.mp h3).resolve_left hγ)
    rw [Int.card_Icc] at this; omega
  calc #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0}
      ≤ #(({((0 : ℤ), (0 : ℤ))} ×ˢ aux_sym_8115) ∪
        ({u ∈ aux_sym_8115 | u.1 = 0} ×ˢ {t ∈ aux_sym_8115 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})) :=
        card_le_card hsub
    _ ≤ #({((0 : ℤ), (0 : ℤ))} ×ˢ aux_sym_8115) +
        #({u ∈ aux_sym_8115 | u.1 = 0} ×ˢ {t ∈ aux_sym_8115 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) :=
        card_union_le _ _
    _ ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
        rw [card_product, card_singleton, one_mul, h_step_24503, card_product]
        have := Nat.mul_le_mul hA hB
        nlinarith

private lemma eq_zero_of_zmod_prime_lem_5 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.2.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ ?_) (eq_zero_of_zmod_prime_lem_6 p α β γ hγ N M hMp)
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.1, by rw [eq_of_zmod_lem_8]; exact hz.2.2⟩
  · intro z _ w _ h
    exact Prod.swap_injective h

private lemma zmod_ne_zero_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (N M : ℕ) (h_step_16365 : N < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} ≤
    #{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} := by
  set S := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M
  set σ : ℤ × ℤ → ZMod p := fun u => (u.2 : ZMod p) / (u.1 : ZMod p) with hσ
  have hsub : {z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} ⊆
      {z ∈ S ×ˢ S | σ z.1 = zmodPrimeDef_21 α β γ (σ z.2)} := by
    rintro ⟨⟨u₁, aux_sym_2424⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hu1, hu2⟩, aux_sym_799, aux_sym_4050⟩, h1, h2, h3⟩ := hz
    simp only [S, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hu1, h1⟩, hu2⟩, ⟨aux_sym_799, h2⟩, aux_sym_4050⟩, ?_⟩
    have hx : (u₁ : ZMod p) ≠ 0 :=
      zmod_ne_zero_lem_2 h1 (by have := abs_le.mpr hu1; omega)
    have hy : (t₁ : ZMod p) ≠ 0 :=
      zmod_ne_zero_lem_2 h2 (by have := abs_le.mpr aux_sym_799; omega)
    exact eq_of_zmod_prime_lem_5 hd hx hy h3
  have h2 := le_of_finset_lem_31 S S σ (fun t => zmodPrimeDef_21 α β γ (σ t))
  have h3 : #{z ∈ S ×ˢ S | zmodPrimeDef_21 α β γ (σ z.1) = zmodPrimeDef_21 α β γ (σ z.2)} =
      #{z ∈ S ×ˢ S | σ z.1 = σ z.2} := by
    congr 1
    exact filter_congr fun z _ => (injective_of_zmod_prime_lem hγ hd).eq_iff
  have h4 := card_le_card hsub
  change _ ≤ #{z ∈ S ×ˢ S | σ z.1 = σ z.2}
  omega

private lemma aux_le_lem_4588 (a b P : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (h_step_29513 : 4 * b < P) :
    2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) + 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) +
      (4 * (2 * a) * (2 * b) / P + 1) *
        (8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2) ≤
      10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hP : 0 < P := by linarith
  have h_step_45814 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hale : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h_step_25127 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have aux_sym_9233 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab (by linarith)
  have h_step_3601 : 0 ≤ log a := log_nonneg ha
  have h_step_11388 : log (2 * a) = log 2 + log a := log_mul two_ne_zero (by linarith)
  have aux_sym_7560 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have h_step_24669 : 0 < log 2 := log_pos one_lt_two
  have h_step_14704 : 0 ≤ 1 + log (2 * a) := by rw [h_step_11388]; linarith
  have aux_sym_9303 : 1 + log (2 * a) ≤ 2 * (1 + log a) := by rw [h_step_11388]; linarith
  have hL2 : (1 + log (2 * a)) ^ 2 ≤ 4 * (1 + log a) ^ 2 := by
    have := pow_le_pow_left₀ h_step_14704 aux_sym_9303 2
    linarith [show (2 * (1 + log a)) ^ 2 = 4 * (1 + log a) ^ 2 by ring]
  have h_step_44469 : 1 ≤ (1 + log a) ^ 2 := one_le_pow₀ (by linarith)
  have hY : a * b ≤ a * b * (1 + log a) ^ 2 := le_mul_of_one_le_right (by linarith) h_step_44469
  have h_step_50011 : a * b * (1 + log (2 * a)) ^ 2 ≤ a * b * (4 * (1 + log a) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have e1 : 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) = 32 * (a * b) + 8 * a + 8 * b + 2 := by
    ring
  have e2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 =
      32 * (a * b * (1 + log (2 * a)) ^ 2) + 16 * (a * a) + 8 * a + 1 := by ring
  have t2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 ≤
      153 * (a * b * (1 + log a) ^ 2) := by
    rw [e2]; nlinarith
  have hX : 0 ≤ a * b / P := by positivity
  have h_step_22440 : 4 * (2 * a) * (2 * b) / P = 16 * (a * b / P) := by ring
  have aux_sym_9222 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 16 * (a * b / P) + 1)
  have hXY : 0 ≤ a * b / P * (a * b * (1 + log a) ^ 2) := by positivity
  rw [h_step_22440, e1]
  have aux_sym_7858 : 10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 =
      10 ^ 5 * (a * b * (1 + log a) ^ 2) + 10 ^ 5 * (a * b / P * (a * b * (1 + log a) ^ 2)) := by
    ring
  have aux_sym_755 : (16 * (a * b / P) + 1) * (153 * (a * b * (1 + log a) ^ 2)) =
      2448 * (a * b / P * (a * b * (1 + log a) ^ 2)) + 153 * (a * b * (1 + log a) ^ 2) := by ring
  rw [aux_sym_7858]
  linarith

private lemma log_eq_zero_of_zmod_prime_lem (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (h_step_44554 : 4 * B < p) :
    (#{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ))
        ×ˢ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        zmodDef_265 α β γ z.1 z.2 = 0} : ℝ) ≤
      10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2 := by
  set aux_sym_8115 := Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
    Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  have hsplit : {z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | zmodDef_265 α β γ z.1 z.2 = 0} ⊆
      ({z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} ∪
        {z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.2.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0}) ∪
        {z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    by_cases h1 : z.1.1 = 0
    · exact Or.inl (Or.inl ⟨hz.1, h1, hz.2⟩)
    by_cases h2 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz.1, h2, hz.2⟩)
    exact Or.inr ⟨hz.1, h1, h2, hz.2⟩
  have hcard := (card_le_card hsplit).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h_step_13420 := eq_zero_of_zmod_prime_lem_6 p α β γ hγ (2 * A) (2 * B) (by omega)
  have h_step_55255 := eq_zero_of_zmod_prime_lem_5 p α β γ hγ (2 * A) (2 * B) (by omega)
  have h_step_29835 := zmod_ne_zero_of_prime_lem_6 p α β γ hγ hd (2 * A) (2 * B) (by omega)
  have hE := zmod_log_ne_zero_of_prime_lem p (2 * A) (2 * B) (by omega)
  have aux_sym_10311 : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
  have aux_sym_519 : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
  have h_step_36341 : (#{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} : ℝ) ≤
      (4 * (2 * (A : ℝ)) * (2 * (B : ℝ)) / p + 1) *
        (8 * (2 * (A : ℝ) * (2 * (B : ℝ)) * (1 + log (2 * (A : ℝ))) ^ 2) +
          (2 * (2 * (A : ℝ)) + 1) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_step_29835 |>.trans hE
    rw [aux_sym_10311, aux_sym_519] at this
    exact this
  have h_step_19247 : (#{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_step_13420
    push_cast at this ⊢
    exact this
  have h_step_13445 : (#{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.2.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_step_55255
    push_cast at this ⊢
    exact this
  have h_step_31557 : (#{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | zmodDef_265 α β γ z.1 z.2 = 0} : ℝ) ≤
      #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} +
      #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.2.1 = 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} +
      #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ zmodDef_265 α β γ z.1 z.2 = 0} := by
    exact_mod_cast hcard
  have := aux_le_lem_4588 A B p (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast h_step_44554)
  linarith

private lemma zmod_eq_lem_92 {p : ℕ} (x y : ZMod p) :
    (![x, y] : Fin 2 → ZMod p) = x • ![1, 0] + y • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma eq_of_zmod_lem_26 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y : ZMod p) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have aux_sym_1264 : ∀ v w, Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar]; ring
  rw [zmod_eq_lem_92, aux_sym_1264, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

private lemma eq_of_zmod_lem_178 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y x' y' : ZMod p) :
    QuadraticMap.polar Q ![x, y] ![x', y'] = 2 * Q ![1, 0] * x * x' +
      QuadraticMap.polar Q ![1, 0] ![0, 1] * (x * y' + y * x') + 2 * Q ![0, 1] * y * y' := by
  rw [zmod_eq_lem_92 x y, zmod_eq_lem_92 x' y']
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    smul_eq_mul, nsmul_eq_mul]
  rw [QuadraticMap.polar_comm (⇑Q) ![0, 1] ![1, 0]]
  push_cast; ring

private lemma ne_zero_of_zmod_prime_lem {p : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (hnd : ∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) (hc : Q ![0, 1] ≠ 0)
    (aux_sym_2390 : (2 : ZMod p) ≠ 0) :
    2 * Q ![1, 0] * (2 * Q ![0, 1]) - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  intro hdisc
  have aux_sym_6589 := hnd ![2 * Q ![0, 1], -QuadraticMap.polar Q ![1, 0] ![0, 1]] (fun u => by
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, eq_of_zmod_lem_178]
    linear_combination (u 0) * hdisc)
  have h0 := congrFun aux_sym_6589 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact mul_ne_zero aux_sym_2390 hc h0

theorem aux_lem_30647 : zmodPrimeLogDef_3 := by
  intro p _ Q A B s hnd hc hA hAB h_step_44554
  have aux_sym_2390 : (2 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_lem_2 (p := p) (x := 2) two_ne_zero
      (by rw [abs_two]; exact_mod_cast (by omega : 2 < p))
    simpa using this
  have hγ : 2 * Q ![0, 1] ≠ 0 := mul_ne_zero aux_sym_2390 hc
  have hd := ne_zero_of_zmod_prime_lem Q hnd hc aux_sym_2390
  set aux_sym_8115 := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B with h_step_523
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := le_of_finset_lem_31 aux_sym_8115 aux_sym_8115
    (fun v : ℤ × ℤ => Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
    (fun v : ℤ × ℤ => ((s : ℤ) : ZMod p) * Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
  have h_step_48525 : #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | ((s : ℤ) : ZMod p) * Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} =
      #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    congr 1
    exact filter_congr fun z _ => mul_right_inj' hs
  have h2 : #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) ×ˢ
          (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        zmodDef_265 (2 * Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (2 * Q ![0, 1])
          z.1 z.2 = 0} := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2))) ?_ ?_
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ hz
      simp only [aux_sym_8115, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, aux_sym_10106⟩, h7, h_step_21241⟩, h⟩ := hz
      push_cast
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        by omega⟩, ?_⟩
      rw [eq_of_zmod_lem_26 Q (v₁ : ZMod p) v₂, eq_of_zmod_lem_26 Q (w₁ : ZMod p) w₂] at h
      simp only [zmodDef_265]
      push_cast
      linear_combination 2 * h
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ _ ⟨⟨v₁', v₂'⟩, ⟨w₁', w₂'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      omega
  have h3 := log_eq_zero_of_zmod_prime_lem p _ _ _ hγ hd A B hA hAB h_step_44554
  have h4 : #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ aux_sym_8115 ×ˢ aux_sym_8115 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    rw [h_step_48525] at h1; omega
  exact (Nat.cast_le.mpr (h4.trans h2)).trans h3

end AuxNs3019
