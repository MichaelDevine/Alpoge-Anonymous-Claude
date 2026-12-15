import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654

variable [PolynomialRingsNs10]


private theorem combinatorics_graph_le_lem_2824 (k : ℕ) : 100 * k ^ 3 ≤ PolynomialRingsNs10.sz k :=
    by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega

private theorem combinatorics_graph_le_lem_1328 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < CoreArithmeticNs200.polynomialRingsDef_958 k s j ∧ 0 ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (j - 1) ∧ CoreArithmeticNs200.polynomialRingsDef_958 k s (j
        - 1) ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ CoreArithmeticNs200.polynomialRingsDef_56 k s ∧ CoreArithmeticNs200.polynomialRingsDef_56 k s ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * CoreArithmeticNs200.polynomialRingsDef_1106 k) := by
    unfold CoreArithmeticNs200.polynomialRingsDef_1106; apply one_div_pos.mpr; nlinarith
  have hr : CoreArithmeticNs200.polynomialRingsDef_1178 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold CoreArithmeticNs200.polynomialRingsDef_1178; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : CoreArithmeticNs200.polynomialRingsDef_958 k s j = 1 / (4 * CoreArithmeticNs200.polynomialRingsDef_1106 k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold CoreArithmeticNs200.polynomialRingsDef_958; rw [if_neg (by omega), hr]
  have hc1 : CoreArithmeticNs200.polynomialRingsDef_958 k s 1 = 1 / (4 * CoreArithmeticNs200.polynomialRingsDef_1106 k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold CoreArithmeticNs200.polynomialRingsDef_958; rw [if_neg (by omega), hr]
  have hcpos : 0 < CoreArithmeticNs200.polynomialRingsDef_958 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have h_lt_hyp_624 : 0 < CoreArithmeticNs200.polynomialRingsDef_958 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have h_le_hyp_6356 : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (j - 1) ∧ CoreArithmeticNs200.polynomialRingsDef_958 k s (j - 1) ≤
      CoreArithmeticNs200.polynomialRingsDef_958 k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : CoreArithmeticNs200.polynomialRingsDef_958 k s (j - 1) = 1 / (4 * CoreArithmeticNs200.polynomialRingsDef_1106 k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold CoreArithmeticNs200.polynomialRingsDef_958; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : CoreArithmeticNs200.polynomialRingsDef_958 k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold CoreArithmeticNs200.polynomialRingsDef_958; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have h_step_hyp_7972 : CoreArithmeticNs200.polynomialRingsDef_56 k s = CoreArithmeticNs200.polynomialRingsDef_958 k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold CoreArithmeticNs200.polynomialRingsDef_56; rw [← hr]; ring
  have h_le_hyp_12440 : CoreArithmeticNs200.polynomialRingsDef_958 k s 1 ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, h_le_hyp_6356.1, h_le_hyp_6356.2, ?_, ?_⟩
  · rw [h_step_hyp_7972]; exact div_nonneg (mul_nonneg h_lt_hyp_624.le hr0.le) (by norm_num)
  · rw [h_step_hyp_7972]
    have := mul_le_mul_of_nonneg_right h_le_hyp_12440 hr0.le
    linarith

private theorem combinatorics_graph_le_lem_1788 (K R w c e c1 mvpolyPolyDef_720 mu ga core_arithmetic_mem_lem_514 S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (h_le_hyp_7092 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (h_step_hyp_44052 : 0 ≤ mvpolyPolyDef_720) (h_step_hyp_7972 : mvpolyPolyDef_720 ≤ w / 20) (h_eq_hyp_9392 : mu ≤ (1 + 2 * K) * mvpolyPolyDef_720) (h_le_hyp_11362 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (h_le_hyp_13370 : core_arithmetic_mem_lem_514 ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * mvpolyPolyDef_720) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * mvpolyPolyDef_720 ≤ S) :
    c * core_arithmetic_mem_lem_514 + mu + mvpolyPolyDef_720 + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have h_mvpoly_poly_eq_hyp_2 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have h_step_hyp_14068 : 0 < R := by linarith
  have abs_sum_le_lem_246 : 0 ≤ 1 / R := one_div_nonneg.mpr h_step_hyp_14068.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR abs_sum_le_lem_246
    have h_supp_mem_hyp_58 : R * (1 / R) = 1 := mul_one_div_cancel h_step_hyp_14068.ne'
    linarith
  have h_le_hyp_13050 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have h_le_hyp_2618 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have PolynomialRingsNs1186 := mul_le_mul_of_nonneg_left hF h_le_hyp_13050
  have MatrixLinearNs1124 := mul_le_mul_of_nonneg_left hF h_le_hyp_2618
  have CoreArithmeticNs3744 : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have PolynomialRingsNs244 : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right h_le_hyp_7092 hu1
  have BinaryPolynomial : mvpolyPolyDef_720 * (1 / K) ≤ mvpolyPolyDef_720 := mul_le_of_le_one_right h_step_hyp_44052 hu1
  have MatrixLinearNs1854 : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg h_le_hyp_7092 (mul_nonneg (by positivity) abs_sum_le_lem_246)
  have CoreArithmeticNs1156 : 0 ≤ mvpolyPolyDef_720 * (K ^ 2 * (1 / R)) := mul_nonneg h_step_hyp_44052 (mul_nonneg (by positivity) abs_sum_le_lem_246)
  have PolynomialRingsNs612 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga h_le_hyp_11362 hw
  have ArtinGaloisNs2836 : mvpolyPolyDef_720 * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul h_step_hyp_7972 hga h_le_hyp_11362 (by linarith)
  have AbelianHeightsNs278 : K * mvpolyPolyDef_720 ≤ K * (w / 20) := mul_le_mul_of_nonneg_left h_step_hyp_7972 hK0.le
  have DiscrFinrankLogStruct46 : mvpolyPolyDef_720 ≤ K * mvpolyPolyDef_720 := le_mul_of_one_le_left h_step_hyp_44052 hK
  have ArtinGaloisNs894 : 12 * K ^ 4 * w * core_arithmetic_mem_lem_514 ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left h_le_hyp_13370 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have MatrixLinearNs328 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right MatrixLinearNs328 hw
  have LinearRecurrenceNs110 : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans MatrixLinearNs328) hw
  have MatrixLinearNs2616 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw h_mvpoly_poly_eq_hyp_2
  linarith

private theorem sum_le_of_card_lem_10 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have h_abs_hyp_36 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb h_ne_zero_hyp_1506
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have h_eq_hyp := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => h_abs_hyp_36 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

private theorem sum_le_of_card_lem_26 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (h_step_hyp_14068 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have h_le_hyp_3118 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr h_step_hyp_14068.le)
  have h_sum_le_hyp_20 : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have h_abs_hyp_36 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact h_le_hyp_3118
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum h_abs_hyp_36
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h_le_hyp_3118)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard h_le_hyp_3118
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have core_arithmetic_prop_lem_2620 : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have matrix_linear_eq_lem_5150 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left h_sum_le_hyp_20 (by linarith)
  linarith

theorem combinatorics_graph_le_lem_1018 : CardSumStruct10 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ core_arithmetic_eq_lem_9948 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h_mvpoly_poly_eq_hyp_2 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (PolynomialRingsNs10.sz k : ℝ) := by exact_mod_cast combinatorics_graph_le_lem_2824 k
  have h_step_hyp_14068 : (0 : ℝ) < PolynomialRingsNs10.sz k := by linarith
  have h_mem_hyp_384 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : CoreArithmeticNs200.polynomialRingsDef_1178 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k := by rw [heC]; positivity
  have h_le_hyp_2690 : CoreArithmeticNs200.polynomialRingsDef_1178 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have h_le_hyp_12408 : CoreArithmeticNs200.polynomialRingsDef_1178 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) h_le_hyp_2690
  have h_le_hyp_8386 : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k / k := div_nonneg he0 hK0.le
  have h_sum_lt_hyp_6 : ∀ j, j < s → ∑ f, (g j f : ℝ) * core_arithmetic_eq_lem_9948 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * core_arithmetic_eq_lem_9948 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right h_mem_hyp_384 (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have h_le_hyp_2264 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := h_sum_lt_hyp_6 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have polynomial_rings_le_lem_1402 : ∀ l, ⌈(τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊ < PolynomialRingsNs10.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) h_step_hyp_14068.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (PolynomialRingsNs10.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) h_step_hyp_14068.le
    have h3 : (⌈(τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊ : ℝ) < PolynomialRingsNs10.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊ ≤ k * k * PolynomialRingsNs10.sz
      k := by
    intro i
    have h_eq_hyp_1808 := h_le_hyp_2264 i i.isLt
    have h_le_hyp_8336 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ) := mul_nonneg
        (by linarith) h_step_hyp_14068.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (PolynomialRingsNs10.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_14068.le
    have h4 : (PolynomialRingsNs10.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (PolynomialRingsNs10.sz k : ℝ) := le_mul_of_one_le_left h_step_hyp_14068.le hK2
    have h3 : (⌈(γ i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * PolynomialRingsNs10.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊, polynomial_rings_le_lem_1402 l⟩,
      fun i => ⟨⌈(γ i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ core_arithmetic_eq_lem_9948 i f)), ?_, ?_, ?_⟩

  · unfold IsPolynomialRingsLePred162
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) h_step_hyp_14068.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k) * (PolynomialRingsNs10.sz k : ℝ))
      have h3 : (τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k + 3 / (PolynomialRingsNs10.sz k : ℝ)) * (PolynomialRingsNs10.sz k : ℝ) = (τ l +
          CoreArithmeticNs200.polynomialRingsDef_1178 k / k) *
          (PolynomialRingsNs10.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) h_step_hyp_14068.ne']
      unfold absDef_326
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ h_step_hyp_14068]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ h_step_hyp_14068, h3]
        apply max_le <;> linarith
    · intro i
      unfold polynomialRingsDef_1094
      dsimp only
      rw [le_div_iff₀ h_step_hyp_14068]
      exact Nat.le_ceil _
  · unfold IsSumLePred82
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold CoreArithmeticNs200.polynomialRingsDef_110 CoreArithmeticNs200.polynomialRingsDef_986 CoreArithmeticNs200.polynomialRingsDef_622 polynomialRingsDef_1094
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_poly_hyp_90, h_le_hyp_552, h_ne_zero_hyp_2022, h_norm_hyp_76⟩ := combinatorics_graph_le_lem_1328 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ CoreArithmeticNs200.polynomialRingsDef_958 k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have h_eq_hyp_9392 : CoreArithmeticNs200.polynomialRingsDef_1194 k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * CoreArithmeticNs200.polynomialRingsDef_56 k s := by
        unfold CoreArithmeticNs200.polynomialRingsDef_1194
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_2022
      have h_le_hyp_13370 : (⌈(γ ↑i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ)⌉₊ : ℝ) / (PolynomialRingsNs10.sz k : ℝ) ≤
          γ ↑i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k + 1 / (PolynomialRingsNs10.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k + 1 / (PolynomialRingsNs10.sz k : ℝ)) * (PolynomialRingsNs10.sz k : ℝ) =
            (γ ↑i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k) * (PolynomialRingsNs10.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel h_step_hyp_14068.ne'
        rw [div_le_iff₀ h_step_hyp_14068, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) h_step_hyp_14068.le)).le
      refine combinatorics_graph_le_lem_1788 (k : ℝ) (PolynomialRingsNs10.sz k : ℝ) (CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1)) * h12) heC h_poly_hyp_90 h_le_hyp_552 h_ne_zero_hyp_2022 h_norm_hyp_76 h_eq_hyp_9392 hi.2.1
        (h_le_hyp_2264 i i.isLt) h_le_hyp_13370 ?_
      refine sum_le_of_card_lem_26 _ (k : ℝ) (PolynomialRingsNs10.sz k : ℝ) _ (CoreArithmeticNs200.polynomialRingsDef_56 k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => core_arithmetic_eq_lem_9948 ↑i f) hK0.le h_step_hyp_14068 (by linarith) h_ne_zero_hyp_2022 h_mem_hyp_384 (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold CoreArithmeticNs200.polynomialRingsDef_986 CoreArithmeticNs200.polynomialRingsDef_622
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_poly_hyp_90, -, h_ne_zero_hyp_2022, -⟩ := combinatorics_graph_le_lem_1328 k s (↑i + 1) hk (by omega) (by omega)
      have hb : CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1) - 2 * CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1 - 1) - 4 *
          CoreArithmeticNs200.polynomialRingsDef_56 k s ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1) :=
          by linarith
      exact sum_le_of_card_lem_10 _ (k : ℝ) (CoreArithmeticNs200.polynomialRingsDef_958 k s (↑i + 1)) _ (CoreArithmeticNs200.polynomialRingsDef_56 k s)
          (fun f => g ↑i f)
        (fun f => core_arithmetic_eq_lem_9948 ↑i f) hK0.le hcpos.le hb h_ne_zero_hyp_2022 h_mem_hyp_384
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end ExplicitBounds.MatrixLinearNs2654
