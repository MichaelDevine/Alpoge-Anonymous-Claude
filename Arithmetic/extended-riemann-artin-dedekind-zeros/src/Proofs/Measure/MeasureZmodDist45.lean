module

public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureDistLogLe9
public import Proofs.Measure.MeasureDistExpLe2
public import Proofs.Measure.MeasureFilterDistLe24
public import Proofs.Prime.PrimeLogNnrealEq
public import Proofs.Metric.DistNnrealEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureZmodNs68

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem of_zmod_log_lem_4 (w : aux_sym_9833.AuxNs1686) (s : AuxStruct286) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (aux_sym_5417 : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.AuxNs3805 s Q₀ a) (B₀ : aux_sym_1797 → ZMod Q₀) (X : aux_sym_1797 → ZMod q) (hBX : AuxNs2909 (aux_sym_352 B₀ X)) :
    w.aux_sym_49 (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := aux_sym_3104.1 hBX
  have hV : AuxNs2909 (aux_sym_76 B₀ (aux_sym_1850 X)) :=
    (Indep.aux_sym_4519 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with h_step_53689
  set G := s.G with h_step_15761
  have hT : 100 ≤ T := s.aux_sym_5686
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_44386 : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have h_step_12380 : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have h_step_41943 : T ≤ G := le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) hG
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_13605 : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans h_step_12380) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, h_step_44386, hG]
  have h_step_26694 : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, h_step_13605]
  obtain ⟨y₀, hy₀, h_step_16113⟩ := J₀.approx _ hV
  have h_step_14151 : H B₀ ≤ T ^ 2 := by
    rw [AuxNs2909.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right aux_sym_9572 aux_sym_4786.le
    have e : T ^ 2 = T * T := by ring
    linarith only [aux_sym_5417, h, e, aux_sym_4786]
  have aux_sym_6035 : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, h_step_49690, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 hB.1 (σ := T) (δ := 1 / (10 * T)) aux_sym_9572 aux_sym_6035 hδ1 h_step_14151
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ aux_sym_4939
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [h_step_26694]
      _ ≤ G ^ 8 := le_self_pow₀ aux_sym_4939 (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := log_sum_iff_lem hxw
  have h_step_8625 : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have h_step_31917 : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have h_step_39134 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have h_step_42648 : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_9278 : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [aux_sym_9278, pow_pos aux_sym_4786 3]
    linarith only [h1, h2, h_step_13605]
  have h_step_44523 : B₁ ≤ G := by
    have aux_sym_9278 : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [aux_sym_9278, aux_sym_9572]
    rw [hB₁]; linarith only [this, h_step_13605]
  have aux_sym_7803 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_35702 : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [h_step_26694]) h_step_41509.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [h_step_35702, h_step_26694]
  have h_step_7829 : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_step_35702, h_step_41943])
  have h_step_5508 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  obtain ⟨w₁, hw₁, h_step_24435, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hS2 h_step_7829 hδ1 aux_sym_7803 (h_step_42648.trans aux_sym_7803) aux_sym_7803
    (h_step_44523.trans aux_sym_7803) h_step_5508 hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have h_step_50908 : 1 / (10 * T) ≤ 1 := hδ1
  have h_step_46111 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_49057 : 0 ≤ Real.log G := Real.log_nonneg aux_sym_4939
  have h_step_17894 : G ≤ R₂ := by rw [hR₂]; linarith
  have h_step_11720 : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have h_step_18914 : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_step_17229 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl h_step_17229 (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_step_26694 (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [h_step_35702, pow_pos h_step_41509 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, h_step_44523]
  have h_step_13675 : 0 < R₂ := by linarith
  have aux_sym_7333 : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_step_7190 : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 aux_sym_7333
  have h_step_30151 : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have h_step_49472 : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one aux_sym_7333.le
    have h_step_30231 : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_11720 (by norm_num)) h_step_41943 aux_sym_4786.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h_step_30231.trans h2b.le) 2
    have h_step_13057 : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ aux_sym_4939
    linarith
  have aux_sym_1374 : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have h_step_25510 : (10 : ℝ) ^ 36 ≤ G ^ 4 := h_step_26694.trans (le_self_pow₀ aux_sym_4939 (by norm_num))
  have h_step_8982 : G ≤ G ^ 8 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_42861 : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have aux_sym_5782 : (100 : ℝ) ≤ G ^ 8 := by linarith only [h_step_8982, h_step_26694]
  have h_step_52908 : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_step_35702, h_step_42861, h_step_41943])
  have h_step_32061 : R₂ ≤ G ^ 8 := by linarith only [h_step_11720, h_step_35702, h_step_42861, h_step_41509]
  have h_step_29005 : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    linarith
  have h_step_44574 : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [h_step_25510])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, aux_sym_1374, h_step_49472]
  obtain ⟨w₂, hw₂, h_step_10418, -⟩ := dist_log_le_lem_48 w.aux_sym_8186 ω aux_sym_5782 h_step_52908 hδ1 h_step_32061 h_step_29005 hX.1 hw₁ h_step_7190 h_step_44574
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    linarith only [h1, h_step_35702, aux_sym_4939, h_step_11720, h_step_50908]
  · have h_step_42574 : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_step_44964 : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have aux_sym_8200 : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB h_step_42574 h_step_44964 (by positivity)
    have aux_sym_9153 : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have h_step_42554 : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) h_step_25510) (by positivity)
    have h_step_48463 : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have aux_sym_10106 : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ aux_sym_4939
    linarith only [aux_sym_8200, aux_sym_9153, h_step_42554, h_step_48463, h_step_18914, aux_sym_10106]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt h_step_30151
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (aux_decl_921 X w₁) (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)) ≤
        dist w₁ (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀) := AuxNs57.dist_le_lem_256 X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀)
    have aux_sym_5663 := aux_sym_10020.dist_lem_19 y₀ s₀ (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X))) (aux_sym_9505 w.A.toAuxStruct53 B₀)
    have aux_sym_6133 := dist_triangle w₂ (aux_decl_921 X w₁) (aux_decl_921 X (J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀))
    have aux_sym_7719 : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT aux_sym_4786.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 aux_sym_4786
      linarith only [ht]
    linarith only [h_step_10418, hq, d2, d3, aux_sym_5663, aux_sym_6133, h_step_24435, h_step_16113, h_step_49690, aux_sym_7719, hsum]

end aux_sym_10207.MeasureZmodNs68
