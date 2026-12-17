module
public import Proofs.Measure.MeasurePolyZmodLt2
public import Proofs.Polynomial.PolyZmodPrime7

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs1091 Polynomial

theorem aux_eq_lem_13153 (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem aux_le_lem_1161 (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem aux_le_lem_6554 {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have aux_sym_1068 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have aux_sym_1068 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem le_of_zmod_finset_lem_9 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    ∃ i : ℕ, aux_sym_2569 (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (aux_sym_2569 (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        aux_sym_2569 (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := aux_ne_zero_lem_754 h hD
  have h_step_19176 : aux_sym_6382 f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [aux_sym_4180, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [sum_mem_of_poly_finset_lem a N h hD]
  simp_rw [of_zmod_lem_195 hc h_step_19176 i, aux_sym_4180]
  have h_step_2868 := card_sum_le_of_poly_lem hW N
  rw [h3] at h_step_2868
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at h_step_2868 ⊢
  push_cast
  simp only [aux_eq_lem_13153]
  have aux_sym_2439 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize aux_sym_7900 x (aux_sym_6382 f₀ g₀) (aux_sym_5435 x f₀ g₀) = o₁ at h_step_2868 ⊢
  generalize aux_sym_7900 y (aux_sym_6382 f₀ g₀) (aux_sym_5435 y f₀ g₀) = o₂ at h_step_2868 ⊢
  generalize aux_sym_7900 z (aux_sym_6382 f₀ g₀) (aux_sym_5435 z f₀ g₀) = aux_sym_2174 at h_step_2868 ⊢
  generalize aux_sym_6382 f₀ g₀ = D at h_step_2868 ⊢
  generalize (p : ℤ) ^ i = q at aux_sym_2439 ⊢
  have hsN : o₁ + o₂ + aux_sym_2174 ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + aux_sym_2174 ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have h_step_6807 := abs_nonneg ((a : ℤ) - q * aux_sym_2174)
  have hqs := mul_le_mul_of_nonneg_left hs aux_sym_2439
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + aux_sym_2174 ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + aux_sym_2174 ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' aux_sym_2439
    nlinarith
  · have h_step_48637 : (o₁ : ℤ) + o₂ + aux_sym_2174 = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + aux_sym_2174 = 2 * D + 1)
    have h_step_12378 : q * ((o₁ : ℤ) + o₂ + aux_sym_2174) = q * (2 * D + 1) := by rw [h_step_48637]
    by_cases heq : o₁ = o₂ ∧ o₂ = aux_sym_2174
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at h_step_12378 ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with aux_sym_8036 | aux_sym_8036
      · have := aux_le_lem_1161 (a : ℤ) aux_sym_2439 aux_sym_8036
        nlinarith
      · have := aux_le_lem_1161 (a : ℤ) aux_sym_2439 aux_sym_8036
        nlinarith

theorem le_of_zmod_nnreal_lem_5 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (aux_sym_10664 N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have h_step_41952 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine le_of_zmod_lem_33 N ω (c := 6) ?_
  intro E f g hfg
  have h_step_43532 : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have h_step_36039 : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg h_step_41952.le h_step_43532.le
  have aux_sym_4153 : (aux_sym_5807 p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := aux_sym_10111 p ω E
  have aux_sym_2090 : (p : ℝ) ^ E * ω < aux_sym_5807 p ω E + 2 := lt_of_nnreal_lem_15 p ω E
  generalize aux_sym_5807 p ω E = a at aux_sym_4153 aux_sym_2090 ⊢
  by_cases hD : aux_sym_6382 f g = 0
  · have h0 := card_le_of_poly_finset_lem_7 a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have h_step_51736 : aux_sym_2569 (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (aux_sym_2569 (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h_step_51736
    linarith
  obtain ⟨i, aux_sym_4939, aux_sym_7803⟩ := le_of_zmod_finset_lem_9 a hN hfg hD
  have hR1 : (aux_sym_2569 (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast aux_sym_4939
  rcases aux_sym_7803 with h0 | ⟨o, ho, hlt⟩
  · have : (aux_sym_2569 (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (aux_sym_2569 (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 h_step_43532.le
    linarith
  · rw [hi] at hR
    have h_step_42453 := aux_le_lem_6554 ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos h_step_43532]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left h_step_42453 h_step_43532.le
    have h5 := mul_le_mul_of_nonneg_right hb2 h_step_43532.le
    nlinarith
  · have h_step_6791 : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω h_step_43532.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) h_step_6791
    nlinarith

end aux_sym_10207.AuxNs4689
