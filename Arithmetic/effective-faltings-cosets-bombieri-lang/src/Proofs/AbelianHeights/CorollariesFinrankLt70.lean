module
public import Proofs.ArtinGalois.CorollariesLogHeightDiscr

public section

namespace Corollaries

open AbcStatement NumberField IsDedekindDomain Module Height Real

section Heights

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_lt_lem_70 : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma log_height_le_lem_88 (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private lemma log_height_finrank_eq_lem_40 (z : F) : logHeight₁ z = finrank ℚ F * ht z := by
  unfold ht
  field_simp [(finrank_lt_lem_70 (F := F)).ne']

private lemma finrank_ne_zero_lem_20 (z : F) (n : ℕ) : ht (z ^ n) = n * ht z := by
  unfold ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma log_height_eq_lem_14 (z : F) : ht z⁻¹ = ht z := by
  unfold ht
  rw [logHeight₁_inv]

private lemma log_height_le_lem_132 (z w : F) : ht (z * w) ≤ ht z + ht w := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le z w

private lemma abelian_heights_le_lem_870 (z w : F) : ht (z - w) ≤ log 2 + ht z + ht w := by
  have hD := finrank_lt_lem_70 (F := F)
  have h := logHeight₁_sub_le z w
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [show log 2 + logHeight₁ z / finrank ℚ F + logHeight₁ w / finrank ℚ F =
      (finrank ℚ F * log 2 + logHeight₁ z + logHeight₁ w) / finrank ℚ F by
    field_simp]
  gcongr

private lemma abelian_heights_le_lem_964 {a x : F} (ha : a ≠ 0) (n : ℕ) :
    n * ht x ≤ ht a + ht (a * x ^ n) := by
  have hx : x ^ n = a⁻¹ * (a * x ^ n) := by field_simp
  have h := log_height_le_lem_132 a⁻¹ (a * x ^ n)
  rw [← hx, finrank_ne_zero_lem_20, log_height_eq_lem_14] at h
  exact h

private lemma abelian_heights_le_lem_654 {a b x y : F} (hb : b ≠ 0) {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) :
    n * ht y ≤ log 2 + ht b + ht (a * x ^ n) := by
  have hy : y ^ n = b⁻¹ * (1 - a * x ^ n) := by
    rw [← heq]
    field_simp
    ring
  have h₁ := log_height_le_lem_132 b⁻¹ (1 - a * x ^ n)
  have h₂ := abelian_heights_le_lem_870 (1 : F) (a * x ^ n)
  have h₃ : ht (1 : F) = 0 := by
    unfold ht
    rw [logHeight₁_one, zero_div]
  rw [← hy, finrank_ne_zero_lem_20, log_height_eq_lem_14] at h₁
  linarith

private lemma val_exists_of_prime_spectrum_lem_6 [DecidableEq F] {a b x y : F} {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) (v : HeightOneSpectrum (𝓞 F))
    (core_arithmetic_eq_lem_15176 : v.valuation F (a * x ^ n) ≠ 1 ∨ v.valuation F (a * x ^ n - 1) ≠ 1) :
    ∃ z ∈ ({a, b, x, y} : Finset F), v.valuation F z ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h₁ : a * x ^ n - 1 = -(b * y ^ n) := by linear_combination heq
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hcon
  obtain ⟨hva, hvb, hvx, hvy⟩ := hcon
  rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
  · exact core_arithmetic_eq_lem_15176 (by rw [map_mul, map_pow, hva, hvx, one_pow, one_mul])
  · exact core_arithmetic_eq_lem_15176 (by rw [h₁, Valuation.map_neg, map_mul, map_pow, hvb, hvy, one_pow, one_mul])

omit [Field F] [NumberField F] in
private lemma sum_le_lem_326 [DecidableEq F] {f : F → ℝ} (hf : ∀ z, 0 ≤ f z)
    (a : F) (s : Finset F) : ∑ z ∈ insert a s, f z ≤ f a + ∑ z ∈ s, f z := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

private lemma card_sum_le_lem_154 [DecidableEq F] (a b x y : F) :
    ∑ z ∈ ({a, b, x, y} : Finset F), ht z ≤ ht a + ht b + ht x + ht y := by
  calc ∑ z ∈ ({a, b, x, y} : Finset F), ht z
      ≤ ht a + ∑ z ∈ ({b, x, y} : Finset F), ht z := sum_le_lem_326 log_height_le_lem_88 _ _
    _ ≤ ht a + (ht b + ∑ z ∈ ({x, y} : Finset F), ht z) := by
        gcongr
        exact sum_le_lem_326 log_height_le_lem_88 _ _
    _ ≤ ht a + (ht b + (ht x + ht y)) := by
        gcongr
        exact (sum_le_lem_326 log_height_le_lem_88 _ _).trans_eq (by rw [Finset.sum_singleton])
    _ = ht a + ht b + ht x + ht y := by ring

end Heights

private lemma abelian_heights_not_lem_12 {n K c s h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hh : c ≤ h) (hn : (K / c + K + 1) * (1 + s) ≤ n) (hb : n * h ≤ K * (1 + s + h)) :
    False := by
  have hq : K / c * c = K := div_mul_cancel₀ K hc.ne'
  have polynomial_rings_eq_lem_1442 : 0 ≤ K / c := div_nonneg hK hc.le
  have h₁ : K / c * (1 + s) + 1 ≤ n - K := by linarith [mul_nonneg hK hs]
  have h₂ : (K / c * (1 + s) + 1) * c ≤ (n - K) * h :=
    mul_le_mul h₁ hh hc.le (by linarith [mul_nonneg polynomial_rings_eq_lem_1442 hs])
  have h₃ : (K / c * (1 + s) + 1) * c = K * (1 + s) + c := by
    rw [add_mul, mul_comm (K / c) (1 + s), mul_assoc, hq]
    ring
  linarith

private lemma sum_mem_lem_496 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (sumDef_84 A C d : ℝ) = ∑ e ∈ Finset.range (d + 1), ((A e 0 : ℝ) + C e) := by
  unfold sumDef_84
  push_cast
  rfl

private lemma abelian_heights_eq_lem_952 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (artinGaloisDef_1132 A C d : ℝ) =
      2 * (5 + sumDef_84 A C d + sumDef_84 A C d * sumDef_84 A C d * d) := by
  unfold artinGaloisDef_1132
  push_cast
  ring

private lemma abelian_heights_eq_lem_2304 (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) :
    (artinGaloisDef_1456 A C g d : ℝ) =
      (artinGaloisDef_1132 A C d : ℝ) / (1 / (g d : ℝ)) + artinGaloisDef_1132 A C d + 1 := by
  unfold artinGaloisDef_1456
  push_cast
  rw [one_div, div_inv_eq_mul]

theorem abelian_heights_eq_lem_1738 : IsArtinGaloisLtPred12 := by
  intro A C g hg hS h_step_hyp_53560 h_le_hyp_930 hA d
  classical
  set c : ℝ := 1 / (g d : ℝ) with h_step_hyp_13634
  have hc : 0 < c := by
    rw [h_step_hyp_13634]
    have : (0 : ℝ) < g d := by exact_mod_cast hg d
    positivity
  set M : ℝ := (sumDef_84 A C d : ℝ) with hM
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  set K : ℝ := (artinGaloisDef_1132 A C d : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKM : K = 2 * (5 + M + M * M * d) := abelian_heights_eq_lem_952 A C d
  intro F _ _ hd a b x y hgen ha hb n hn heq
  rw [abelian_heights_eq_lem_2304] at hn
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hxy, hfin⟩ := hcon
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  set e := finrank ℚ F with he
  have hD : (0 : ℝ) < e := finrank_lt_lem_70
  have hD1 : (1 : ℝ) ≤ e := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_le_hyp_4568 : (e : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : e ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have h_prod_hyp_2 : (A e 0 : ℝ) + C e ≤ M := by
    rw [hM, sum_mem_lem_496]
    exact Finset.single_le_sum (f := fun e' ↦ (A e' 0 : ℝ) + C e')
      (fun e' _ ↦ by positivity) hmem
  have h_mem_hyp_2498 : (A e 0 : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (C e) : (0 : ℝ) ≤ C e)]
  have h_step_hyp_39844 : (C e : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (A e 0) : (0 : ℝ) ≤ A e 0)]
  have h_lt_hyp_1910 := log_height_le_lem_88 a
  have h_step_hyp_32836 := log_height_le_lem_88 b
  have hhx := log_height_le_lem_88 x
  have hhy := log_height_le_lem_88 y
  set hsum := ht a + ht b + ht x + ht y with h_step_hyp_31280
  have h_step_hyp_1454 : 0 ≤ hsum := by positivity
  set t := a * x ^ n with h_step_hyp_29808
  have matrix_linear_exists_lem_1318 : t ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx0)
  have core_arithmetic_eq_lem_1284 : t ≠ 1 := by
    intro h₁
    have : b * y ^ n = 0 := by linear_combination heq - h₁
    exact mul_ne_zero hb (pow_ne_zero _ hy0) this
  have h_step_hyp_15220 : logarithmicRadical t ≤ 2 * hsum := by
    have h₁ := hS F {a, b, x, y} t
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> rw [h] <;> assumption)
      matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 (fun v core_arithmetic_eq_lem_15176 ↦ val_exists_of_prime_spectrum_lem_6 heq v core_arithmetic_eq_lem_15176)
    linarith [card_sum_le_lem_154 a b x y]
  have hdisc : log |(discr F : ℝ)| ≤ M * (d * (1 + hsum)) := by
    have matrix_eq_zero_lem_168 : (1 : ℝ) ≤ 1 + e * hsum := le_add_of_nonneg_right (mul_nonneg hD.le h_step_hyp_1454)
    have h₁ := h_step_hyp_53560 e F rfl {a, b, x, y} (1 + e * hsum) matrix_eq_zero_lem_168
      (fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [log_height_finrank_eq_lem_40]
        have hz' : ht z ≤ hsum := by
          rcases hz with h | h | h | h <;> rw [h] <;> linarith
        have := mul_le_mul_of_nonneg_left hz' hD.le
        linarith) hgen
    have h₂ : (C e : ℝ) * (1 + e * hsum) ≤ M * (1 + e * hsum) :=
      mul_le_mul_of_nonneg_right h_step_hyp_39844 (by linarith)
    have h₃ : 1 + e * hsum ≤ d * (1 + hsum) := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4568 h_step_hyp_1454
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ prop_fld_1538
    linarith
  have h_discr_abs_lt_hyp : 0 ≤ log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hat : ht t ≤ 4 * hsum + M + M * M * d * (1 + hsum) := by
    have h₁ := hA e 0 F rfl t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
    rw [Nat.cast_zero, zero_add, div_one] at h₁
    have h₂ : (A e 0 : ℝ) * (1 + log |(discr F : ℝ)|) ≤ M * (1 + M * (d * (1 + hsum))) := by
      gcongr
    linarith
  have h_log_eq_hyp_6 : log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hnx := abelian_heights_le_lem_964 ha n (x := x)
  have hny := abelian_heights_le_lem_654 hb heq
  have h_le_hyp_12268 : 0 ≤ M * hsum := mul_nonneg prop_fld_1538 h_step_hyp_1454
  have h_le_hyp_9332 : 0 ≤ M * M * d := by positivity
  have hK2 : K / 2 * (1 + hsum) =
      5 + 5 * hsum + M + M * hsum + M * M * d + M * M * d * hsum := by
    rw [hKM]
    ring
  have hbx : (n : ℝ) * ht x ≤ K / 2 * (1 + hsum) := by linarith
  have hby : (n : ℝ) * ht y ≤ K / 2 * (1 + hsum) := by linarith
  set h := max (ht x) (ht y) with hh
  have hch : c ≤ h := by
    rcases not_and_or.mp hfin with hfx | hfy
    · exact (h_le_hyp_930 d F hd x hx0 hfx).trans (le_max_left _ _)
    · exact (h_le_hyp_930 d F hd y hy0 hfy).trans (le_max_right _ _)
  have hbound : (n : ℝ) * h ≤ K * (1 + (ht a + ht b) + h) := by
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxh : ht x ≤ h := le_max_left _ _
    have hyh : ht y ≤ h := le_max_right _ _
    have hmax : (n : ℝ) * h = max ((n : ℝ) * ht x) ((n : ℝ) * ht y) := by
      rw [hh, mul_max_of_nonneg _ _ core_arithmetic_le_lem_1142]
    have hKx := mul_le_mul_of_nonneg_left hxh hK0
    have h_step_hyp_10820 := mul_le_mul_of_nonneg_left hyh hK0
    have h_eq_hyp_436 := mul_nonneg hK0 (add_nonneg h_lt_hyp_1910 h_step_hyp_32836)
    rw [hmax]
    apply max_le <;> linarith
  refine abelian_heights_not_lem_12 hc hK0 (add_nonneg h_lt_hyp_1910 h_step_hyp_32836) hch ?_ hbound
  calc (K / c + K + 1) * (1 + (ht a + ht b)) = (K / c + K + 1) * (1 + ht a + ht b) := by ring
    _ ≤ n := hn

end Corollaries
