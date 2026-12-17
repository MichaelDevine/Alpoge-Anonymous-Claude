module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.General.LogLe70
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs4868

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}


theorem dist_le_lem_239 (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (aux_sym_6129 f (g ⊞₂ Θ) - aux_sym_6129 f g - aux_sym_6129 f Θ) := by
  have h1 := aux_eq_lem_15214 (f ⊞₂ g) Θ
  have h2 := aux_eq_lem_15214 f (g ⊞₂ Θ)
  have h3 := aux_eq_lem_15214 f g
  have h4 := aux_eq_lem_15214 g Θ
  have hd := dist_lem ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have aux_sym_7635 := aux_lem_27896 ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have aux_sym_4725 := aux_lem_27896 f (f ⊞₂ g) Θ
  have aux_sym_5959 := AuxNs3948.aux_eq_lem_5545 f g
  have aux_sym_6145 := aux_lem_27896 (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have aux_sym_8537 := aux_lem_27896 (f ⊞₂ g) g Θ
  have aux_sym_9517 := AuxNs3948.aux_eq_lem_5545 g f
  have aux_sym_8646 := AuxNs3948.aux_eq_lem_5545 Θ g
  rw [aux_sym_7494 g f] at aux_sym_9517
  rw [aux_sym_7494 Θ g] at aux_sym_8646
  have c1 := aux_sym_876 ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := aux_sym_876 ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have aux_sym_10146 := aux_sym_876 (g ⊞₂ Θ) (f ⊞₂ g)
  have aux_sym_10046 := aux_sym_876 (f ⊞₂ g) g
  have aux_sym_4544 := aux_sym_876 (g ⊞₂ Θ) Θ
  have aux_sym_6327 := aux_sym_876 g f
  have aux_sym_6317 := aux_sym_876 Θ g
  nlinarith

theorem dist_eq_lem (y : w.A.M.F) : dist 0 y = aux_sym_2804 y := by
  have h := dist_eq_lem_127 (0 : w.A.M.F) y
  rwa [aux_sym_3680] at h

theorem dist_le_lem_198 (y y' : w.A.M.F) : aux_sym_2804 y ≤ aux_sym_2804 y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [dist_eq_lem, dist_eq_lem, dist_comm y' y] at h
  exact h

theorem dist_le_lem_71 (x y y' : w.A.M.F) :
    aux_sym_6129 x y - aux_sym_6129 x y' ≤ dist y y' * (2 * aux_sym_2804 x + aux_sym_2804 y + aux_sym_2804 y') := by
  have e1 := dist_lem x y
  have e2 := dist_lem x y'
  have t1 : dist x y ≤ aux_sym_2804 x + aux_sym_2804 y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, dist_eq_lem, dist_eq_lem] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have aux_sym_9222 : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := dist_le_lem_198 y y'
  have aux_sym_6544 := dist_le_lem_198 y' y
  rw [dist_comm y' y] at aux_sym_6544
  have aux_sym_6653 := dist_nonneg (x := x) (y := y)
  have aux_sym_1538 := dist_nonneg (x := x) (y := y')
  have aux_sym_5488 := dist_nonneg (x := y) (y := y')
  have aux_sym_1930 := aux_sym_6881 x
  have hn1 := aux_sym_6881 y
  have hn2 := aux_sym_6881 y'
  have h_step_20771 : dist x y' ≤ aux_sym_2804 x + aux_sym_2804 y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, dist_eq_lem, dist_eq_lem] at this
  have key : 2 * (aux_sym_6129 x y - aux_sym_6129 x y') = (aux_sym_2804 y ^ 2 - aux_sym_2804 y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have aux_sym_5336 : aux_sym_2804 y ^ 2 - aux_sym_2804 y' ^ 2 ≤ dist y y' * (aux_sym_2804 y + aux_sym_2804 y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have aux_sym_5555 : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg aux_sym_1538 aux_sym_6653)]
  have aux_sym_3657 : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * aux_sym_2804 x + aux_sym_2804 y + aux_sym_2804 y') :=
    mul_le_mul_of_nonneg_left (by linarith) aux_sym_5488
  nlinarith [mul_nonneg aux_sym_5488 aux_sym_1930, mul_nonneg aux_sym_5488 hn1, mul_nonneg aux_sym_5488 hn2]

theorem aux_lem_28815 {Γ Δ : Type} {Y : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Y Z) {y : w.A.M.F} (hy : aux_sym_34 Y y) :
    aux_sym_34 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem aux_le_lem_8524 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_53049 : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_24568 : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
    rw [Real.rpow_neg_one]
  have h_step_53037 : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← h_step_24568, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 aux_sym_4786.le, Real.sqrt_one]
  have h_step_13103 : 0 < √T := Real.sqrt_pos.2 aux_sym_4786
  have h_step_23329 : √T * √T = T := Real.mul_self_sqrt aux_sym_4786.le
  have h_step_44630 : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← h_step_53037]
    field_simp
    nlinarith [h_step_23329]
  have h_step_41736 : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [h_step_24568, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact h_step_53049
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have aux_sym_4074 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h_step_24319 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have h_step_17696 : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [h_step_24568]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have aux_sym_7858 : 36 / √T = 36 * (1 / √T) := by ring
    have aux_sym_755 : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [h_step_24568]
    rw [e1, e2, aux_sym_7858, h_step_44630, aux_sym_755, h_step_53037]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have h_step_24143 : 14 / T = 14 * p ^ 8 := by rw [h_step_24568]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem aux_le_lem_5601 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := aux_le_lem_8524 T hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_53037 : √T * √T = T := Real.mul_self_sqrt aux_sym_4786.le
  have h_step_13103 : 0 < √T := Real.sqrt_pos.2 aux_sym_4786
  have h_step_14628 : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff aux_sym_4786.ne' h_step_13103.ne']
    linear_combination 36 * h_step_53037
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← h_step_14628]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have h_step_24143 : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem log_le_lem_289 {sc : AuxStruct286} {Q : ℕ} (hT : auxDef_12108 sc) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨h_step_36546, -, h_step_14050⟩ := hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_36546
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_49552 : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := h_step_36546
  clear h_step_36546
  refine ⟨h_step_49552, ?_, ?_⟩
  · have h_step_41701 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_step_41701] at h_step_14050
    have h_step_5496 : (100 : ℝ) ≤ sc.T ^ 18 := le_trans h_step_49552 (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h_step_44895 : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_step_14050 h_step_44895.le
      rwa [inv_mul_cancel₀ h_step_44895.ne'] at this
    rw [le_div_iff₀ aux_sym_4786]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.aux_sym_1729, pow_pos aux_sym_4786 2, pow_pos aux_sym_4786 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt aux_sym_4786.le
    have aux_sym_4074 : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) aux_sym_4786.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_4074 (Real.sqrt_nonneg sc.T)]

end aux_sym_10207.aux_sym_7357.AuxNs4868
