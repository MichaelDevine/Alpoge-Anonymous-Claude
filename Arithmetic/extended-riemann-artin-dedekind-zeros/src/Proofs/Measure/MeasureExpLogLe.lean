module
public import Proofs.Measure.MeasureEventuallyFilter30
public import Proofs.Measure.MeasureLogSqrtEqZero
public import Proofs.Measure.MeasureFilterLogLe8
public import Proofs.Measure.MeasureExpLogEq2
public import Proofs.Measure.MeasureExpLogNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem aux_le_lem_4760 (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem aux_le_lem_1838 {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem aux_le_lem_4525 {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (aux_sym_10642 : 0 ≤ v) (aux_sym_6589 : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu aux_sym_6589 aux_sym_10642 (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := aux_le_lem_1838 hx hab

set_option maxHeartbeats 800000 in
theorem aux_lem_31960 (hH : expNnrealDef_4) (hP : logDef_142) (hG : logSqrtCardDef_3) (hC : logFinsetCardDef_8) : logSumDef_28 := by
  obtain ⟨h_step_42982, cp, hcp, hP1⟩ := hP
  obtain ⟨h_step_31684, C₃, aux_sym_9197⟩ := hC
  obtain ⟨c₂, cG, h_step_31627, aux_sym_4939⟩ := aux_le_lem_1557 hG (max C₃ 0)
  obtain ⟨c₂', h_step_37611, -, aux_sym_7803⟩ := aux_le_lem_1557 hG 1
  obtain ⟨c₄, h_step_53135⟩ := exp_log_le_lem_10
  obtain ⟨h_step_47002, h_step_8187⟩ := exp_log_le_lem_9 hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = h_step_42982 + h_step_31684 + cG + h_step_37611 + c₄ + h_step_47002 + 20 := ⟨_, rfl⟩
  obtain ⟨cS, h_step_52110, h_step_33389⟩ := h_step_8187 ce (by omega)
  intro β₀ hβ₀ h_step_10314
  obtain ⟨c₁, cr, CC, hc₁, h_step_36781, aux_sym_2752⟩ := aux_sym_9197 ce (by omega) β₀ cp hβ₀ h_step_10314 hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ aux_sym_4395 hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have h_step_16383 : 6 ≤ K := by omega
  have h_step_13433 : (6 : ℝ) ≤ K := by exact_mod_cast h_step_16383
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', h_step_49523, -, aux_sym_2909⟩ := aux_sym_2752 ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (h_step_37611 + cS) aux_sym_4395
  obtain ⟨h_step_49529, -, h_step_9506⟩ := hP2 ϑ (A' + 1) aux_sym_4395
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max h_step_49529 h_step_49523) (max ((K : ℝ) * ((cG + h_step_37611 : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have h_step_17970 : h_step_49529 ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_step_30215 : h_step_49523 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_step_42706 : (K : ℝ) * ((cG + h_step_37611 : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h_step_17859 : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h_step_53068 : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans h_step_42706
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, h_step_14680, h_step_20804⟩ := h_step_9506 a
  obtain ⟨aux_sym_905, aux_sym_10452⟩ : ∃ aux_sym_905 : ℝ, aux_sym_905 = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨h_step_7502, aux_sym_6769, aux_sym_8179⟩ := aux_sym_2909 aux_sym_905
  obtain ⟨a₄, h_step_19746⟩ : ∃ a₄ : ℝ, a₄ = max h_step_7502 (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_2996, haM⟩ : ∃ aux_sym_2996 : ℝ, aux_sym_2996 = max a₁ h_step_7502 + 2 := ⟨_, rfl⟩
  have h_step_38477 : a ≤ aux_sym_905 := by rw [aux_sym_10452]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_step_20084 : a₁ ≤ aux_sym_905 := by rw [aux_sym_10452]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_step_30535 : 3 * (K : ℝ) ≤ aux_sym_905 := by rw [aux_sym_10452]; exact le_max_right _ _
  have h_step_29494 : h_step_7502 + 1 ≤ a₄ := by rw [h_step_19746]; linarith [le_max_left h_step_7502 (3 * (K : ℝ))]
  have h_step_13442 : 3 * (K : ℝ) ≤ a₄ := by rw [h_step_19746]; linarith [le_max_right h_step_7502 (3 * (K : ℝ))]
  have h_step_1586 : a₁ + 2 ≤ aux_sym_2996 := by rw [haM]; linarith [le_max_left a₁ h_step_7502]
  have h_step_16263 : h_step_7502 + 2 ≤ aux_sym_2996 := by rw [haM]; linarith [le_max_right a₁ h_step_7502]
  obtain ⟨aux_sym_5078, h_step_36346⟩ : ∃ aux_sym_5078 : ℕ, aux_sym_5078 =
      h_step_52110 * (ce + (h_step_14680 + aux_sym_6769 + c₄) + (cG + h_step_37611) + cS + K + ⌈a⌉₊ + ⌈aux_sym_2996⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈aux_sym_905⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + h_step_37611 + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨h_step_27811, h_step_11685, h_step_36171, h_step_52581⟩ := h_step_36346 ▸ aux_le_lem_4760
    (h_step_52110 * (ce + (h_step_14680 + aux_sym_6769 + c₄) + (cG + h_step_37611) + cS + K + ⌈a⌉₊ + ⌈aux_sym_2996⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈aux_sym_905⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + h_step_37611 + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, aux_sym_5078, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := h_step_20804 B
  obtain ⟨x₂, hx₂⟩ := aux_sym_8179 B
  obtain ⟨x₃, hx₃⟩ := h_step_33389 (h_step_14680 + aux_sym_6769 + c₄) (cG + h_step_37611) K (by omega) ϑ h₀ a aux_sym_2996 aux_sym_4395 h_step_42706 aux_sym_5078 h_step_27811 B
  obtain ⟨x₄, h_step_11152⟩ := log_card_eq_zero_lem C₃ c₂ cG cS aux_sym_4939 CP ϑ A' aux_sym_905 h₀ aux_sym_5078 aux_sym_4395 (by linarith) h_step_17859 h_step_11685 B
  obtain ⟨h_step_53291, h_step_921⟩ := log_le_lem_397 c₂ CP ϑ aux_sym_4395
  obtain ⟨x₅, h_step_39124⟩ := log_card_le_lem_47 c₂' h_step_37611 cS aux_sym_7803 ϑ A a₄ (2 * max CC 0) K aux_sym_5078 aux_sym_4395 h_step_16383 hAK h_step_13442 h_step_36171 B
  obtain ⟨x₆, h_step_8949⟩ := h_step_53135 A a₄ ce cS aux_sym_5078 (by omega) h_step_52581 B
  obtain ⟨x₈, h_step_42129⟩ := log_le_lem_783
  obtain ⟨x₇, h_step_2401⟩ := exp_log_ne_zero_lem_5 (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ aux_sym_4395 hβ₀ h_step_10314
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max h_step_53291 x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, h_step_28230⟩, ⟨h_step_8874, h_step_13333⟩, h_step_15339, h_step_55260, h_step_23563, h_step_6518⟩ := hx
  have h_step_7377 : (1 : ℝ) ≤ x := by linarith only [h_step_6518]
  have hx0 : (0 : ℝ) < x := by linarith only [h_step_6518]
  have h_step_13788 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, h_step_6518]
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_step_27694 : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith only [h_step_53068])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h_step_6518
    linarith only [hη₂, h1, h2]
  have h_step_19161 : (1 : ℝ) ≤ n := (Real.one_le_rpow h_step_7377 aux_sym_4395.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast h_step_19161
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le h_step_7377 (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [h_step_6518]
    linarith only [this, hnx]
  have h_step_3894 : η ≤ x ^ (-h_step_49529) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith only [h_step_17970]))
  have h_step_31853 : η ≤ x ^ (-h_step_49523) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith only [h_step_30215]))
  have h_step_49837 : x ^ (-aux_sym_905) ≤ η := (Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith only [h_step_38477])).trans hη₁
  obtain ⟨m, Λ, h_step_43354, aux_sym_10537, iN, f, G, e₀, aux_sym_7610, hmn, h_step_40416, hPl, hfm, hΛ, h_step_46622, h_step_48528, he₀, h_step_42658⟩ :=
    hx₁ x hx1 η hη₁ h_step_3894 n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have aux_sym_10642 : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [h_step_13788])
  have h_step_19993 : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have h_step_35017 : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one aux_sym_10642
    rw [hG']; linarith only [this, h_step_13788]
  have h_step_55480 : (Fintype.card Λ : ℝ) ≤ x ^ aux_sym_905 := hΛ.trans (Real.rpow_le_rpow_of_exponent_le h_step_7377 h_step_20084)
  have aux_sym_3024 := h_step_921 x h_step_8874 n hn₁ hn₂ m G e₀ hmn h_step_48528 he₀
  obtain ⟨side, hs1, aux_sym_4074, r, N, M', g, k₀, h_step_2939, h_step_3177, hrn, hN, hM', hNM, hgr, h_step_53399, hk₀, h_step_18159, h_step_41195, h_step_42243,
    h_step_48278, h_step_41414⟩ := hx₂ x hx2 η h_step_49837 h_step_31853 n hn₁ hn₂ m Λ f e₀ G G' aux_sym_7610 hmn h_step_55480 h_step_40416 hPl hfm aux_sym_3024 h_step_35017
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_step_36781 (by linarith only [h_step_19161])) h_step_3177
    have h_step_51736 : 0 < r := by exact_mod_cast h0
    omega
  have h_step_41292 : (h_step_2939 : ℝ) ≤ x ^ 2 := by
    have h1 : (h_step_2939 : ℝ) ≤ ((h_step_2939 + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, h_step_48278, h_step_42129 x h_step_23563 n hn₂]
  have h_step_12413 := finset_sum_mem_lem_19 β₀ η n r N g k₀ hrn hgr h_step_41195
  have h_step_14505 : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith only [h_step_29494]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, h_step_12413.1, by rw [h_step_12413.2]; exact h_step_42243, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact aux_le_lem_4525 h_step_7377 hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [h_step_29494, h_step_13442, h_step_13433])
  · intro q _ aux_sym_1386 aux_sym_5010 w sc h hS J
    obtain ⟨sc', hn', hT', hY', aux_sym_7719, h_step_50137, hSE, h_step_14262, h_step_5984, hTY, h_step_49671, h_step_31412, hSup, h_step_51983⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ h_step_18159
    have h_step_54937 : x ^ aux_sym_5078 ≤ sc'.T := by rw [hT']; exact h_step_14262
    have h_step_42107 : 0 < Real.log sc'.Y := by rw [hY']; exact h_step_5984
    have h_step_6104 : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact h_step_49671
    obtain ⟨h_step_34527, h_step_36182⟩ := h_step_42658 w sc' (h * Real.exp (-(k₀ * η))) (hSE h_step_14680 (by omega)) hn'
    have h_step_29335 : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ h_step_7377 (by omega))
    have h_step_24403 : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ aux_sym_2996 := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact aux_le_lem_4525 h_step_7377 hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [h_step_1586])
    have h_step_14046 := h_step_31412 cG (by omega) _ le_rfl h_step_29335 _ h_step_24403
    obtain ⟨E₁, ρ₁, h_step_25023, ε₁, U₁, δ₁, h_step_20384, h_step_55767, h_step_13201, h_step_44265, hU₁, hε₁, ho₁, hδ₁, h_step_51997⟩ :=
      h_step_11152 x h_step_28230 η h_step_25833 hη₂ n hn₁ hn₂ w sc' _ hn' h_step_54937 h_step_42107 h_step_6104 hYB' hSup m Λ f G e₀ side hmn h_step_40416 hfm h_step_55480
        h_step_46622 h_step_48528 he₀ h_step_34527 hs1 aux_sym_4074 h_step_14046 h_step_36182
    obtain ⟨h_step_46619, h_step_33012⟩ := h_step_41414 w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ h_step_25023 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE aux_sym_6769 (by omega)) hn'
    obtain ⟨S₂⟩ := h_step_33012 h_step_20384 h_step_13201 h_step_44265 rfl hU₁ hε₁ ho₁ hδ₁ h_step_51997
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg h_step_19161)
    have h_step_26880 : 0 ≤ max CC 0 := le_max_right _ _
    have h_step_27245 : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [h_step_20384, hL]
    have h_step_31351 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [h_step_19161])).trans (by linarith only [])
    have h_step_25519 : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_step_31351 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have h_step_7328 : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [h_step_13201, h_step_25519]) h_step_26880
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have h_step_7713 : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ aux_sym_2996 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact aux_le_lem_4525 h_step_7377 hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [h_step_16263])
    have h_step_46604 := h_step_31412 h_step_37611 (by omega) _ h_step_29335 le_rfl _ h_step_7713
    obtain ⟨aux_sym_991, E, ρ, o, ε, h_step_12349, h_step_34357, h_step_4308, aux_sym_4735, h_step_53591, h_step_22640, h_step_30364, h_step_6475, h_step_52891, hε0, h_step_6668, ⟨S₃⟩⟩ :=
      h_step_39124 x h_step_13333 η h_step_25833 n hn₁ hn₂ w sc' _ hn' h_step_54937 h_step_42107 h_step_6104 hYB' hSup q aux_sym_1386 aux_sym_5010 r N M' g h_step_2939 G' _ hrn hN hM'
        h_step_53399 hgr h_step_14505 h_step_48278 h_step_19993 h_step_46619 h_step_7328 h_step_46604 S₂
    have h_step_10474 : 1 ≤ aux_sym_5078 := by omega
    have h_step_49552 : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ h_step_7377 h_step_10474
      rw [pow_one] at this; linarith only [this, hS.aux_sym_5686, h_step_6518]
    have aux_sym_8602 : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [h_step_49552]) _) hS.fld_2143
    have h_step_9748 := h_step_8949 x h_step_15339 η h_step_25833 h_step_27694 n hn1 hn₂ w sc sc' h k₀ hS hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_50137
      (hSE c₄ (by omega)) hSup h_step_51983 q aux_sym_1386 aux_sym_5010 r N M' g h_step_2939 aux_sym_991 h_step_37611 E ρ o ε _ _ hr1 hrn hN hM' h_step_41292 h_step_14505 h_step_53399
      hgr (by rw [← hT']; exact h_step_46619) (by rw [← hT']; exact h_step_12349) (by rw [← hT']; exact h_step_34357) h_step_4308 h_step_53591 h_step_22640 h_step_30364 h_step_6475
      (by rw [← hT']; exact h_step_52891) hε0 h_step_6668 le_rfl le_rfl S₃ J
    have h_step_2030 : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [h_step_55767]) h_step_26880
    have h_step_54988 : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le h_step_2030 (mul_nonneg h_step_26880 (add_nonneg (mul_nonneg (by linarith only [h_step_27245]) hL) zero_le_one))
    have h_step_8498 : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [aux_sym_4735, h_step_54988, mul_nonneg h_step_26880 hL, mul_nonneg h_step_26880 h_step_27245, hL, h_step_26880]
    have hnum := h_step_2401 x h_step_55260 η h_step_25833 h_step_27694 n hn₁ hn₂ sc.T h q r N M' g k₀ h_step_2939 aux_sym_991 E h_step_49552 (hTY.trans h_step_49671) aux_sym_8602
      hk₀ h_step_18159 hrn hN hM' hgr h_step_41195 aux_sym_1386 (by rw [← hT']; exact h_step_34357) h_step_8498
    exact fun X hX => AuxNs1686.aux_sym_49.mono w (h_step_9748 X hX) le_rfl hnum le_rfl

end aux_sym_10207.AuxNs4777
