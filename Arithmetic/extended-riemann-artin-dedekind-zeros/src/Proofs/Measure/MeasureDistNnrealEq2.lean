module

public import Proofs.Measure.MeasureZmodLog9
import Proofs.Measure.MeasureNnrealProdEq
import Proofs.Measure.MeasureDistNnreal4
import Proofs.Measure.MeasureZmodDistLe55
import Proofs.Measure.MeasureDistLogLe2
import Proofs.Measure.MeasurableMeasureIntegrableEq28
import Proofs.Measure.MeasureFilterNnrealEq6
import Proofs.Metric.DistNnrealFinset19
import Proofs.Metric.DistNnrealLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1727

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem aux_eq_lem_5825 {f g Θ : w.A.M.F} (h : aux_sym_6129 f (g ⊞₂ Θ) ≤ aux_sym_6129 f g + aux_sym_6129 f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := AuxNs4868.dist_le_lem_239 f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem dist_le_lem_12 {X : Type} [MetricSpace X] [AuxNs355 X] (a b : X) :
    dist (AuxNs355.mid a b) a ≤ dist a b / 2 ∧ dist (AuxNs355.mid a b) b ≤ dist a b / 2 := by
  have h1 := AuxNs355.dist_le_lem_113 a b a
  have h2 := AuxNs355.dist_le_lem_113 a b b
  rw [dist_self, dist_comm a (AuxNs355.mid a b)] at h1
  rw [dist_self, dist_comm b (AuxNs355.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := AuxNs355.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := AuxNs355.mid a b) (y := b)]

theorem dist_le_lem_351 {X : Type} [MetricSpace X] [AuxNs355 X] {a b b' m aux_sym_10304 : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (AuxNs355.mid a b) a)
    (hb : dist m aux_sym_10304 ≤ dist (AuxNs355.mid a b) b) (h_step_4260 : dist aux_sym_10304 b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (AuxNs355.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, aux_sym_1112⟩ := dist_le_lem_12 a b
  have aux_sym_10627 : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m aux_sym_10304 b').trans (by linarith [hb.trans aux_sym_1112])
  have hc := AuxNs355.dist_le_lem_113 a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have aux_sym_6198 : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have aux_sym_6682 : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem aux_le_lem_2116 (hT : auxDef_12108 sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (aux_sym_6653 : 0 ≤ d) :
    √((2 * (√s * aux_decl_302 sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * aux_decl_302 sc 2) + 2 * √(6 * s / sc.T))) ≤
      aux_decl_302 sc 3 * √s := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_36546 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with h_step_53689
  have e2 : aux_decl_302 sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have aux_sym_7858 : aux_decl_302 sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, aux_sym_7858]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with aux_sym_2947
  set aux_sym_2639 := T ^ (-((1 / 3 : ℝ) ^ 3)) with aux_sym_3652
  set t := T ^ (1 / 1000 : ℝ) with ht
  have h_step_2015 : 0 < E2 := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_47071 : 0 < aux_sym_2639 := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_8932 : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have aux_sym_799 : 1 ≤ t := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_39874 : √T * √T = T := Real.mul_self_sqrt aux_sym_4786.le
  have h_step_13103 : 0 < √T := Real.sqrt_pos.2 aux_sym_4786
  have h_step_48463 : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := h_step_36546
  have h_step_19569 : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h_step_48463
  have h_step_6520 : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg aux_sym_4786.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have h_step_26242 : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [h_step_6520, div_le_div_iff₀ aux_sym_4786 h_step_13103]
    nlinarith
  have h_step_14224 : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [aux_sym_2947, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_27110 : 6 / T ≤ E2 ^ 2 := by
    rw [h_step_14224]
    exact h_step_26242.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_52984 : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt h_step_27110
      _ = E2 := Real.sqrt_sq h_step_2015.le
  have h_step_3109 : 0 ≤ √t := Real.sqrt_nonneg t
  have h_step_28653 : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt aux_sym_799
  have h_step_17156 : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_51663 : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_4569 : aux_sym_2639 ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [aux_sym_3652, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_17377 : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := h_step_36546
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have h_step_2030 : 48 * (E2 * √t) ≤ aux_sym_2639 ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have aux_sym_8200 : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = aux_sym_2639 ^ 2 := by
      rw [h_step_51663, h_step_4569, aux_sym_2947, ← Real.rpow_add aux_sym_4786, ← Real.rpow_add aux_sym_4786]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (h_step_17377.trans hc) hpos
      _ = aux_sym_2639 ^ 2 := by rw [mul_comm]; exact aux_sym_8200
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have h_step_12771 : r ^ 2 = s := Real.sq_sqrt hs0
  have h_step_25577 : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have h_step_3339 : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [h_step_25577]
  rw [h_step_3339] at hd
  have h_step_23121 : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have h_step_37854 : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have h_step_21241 : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have h_step_7814 : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (h_step_8932.trans h_step_28653) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have aux_sym_8200 : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (aux_sym_2639 * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * aux_sym_2639 ^ 2 := mul_le_mul_of_nonneg_left h_step_2030 (by positivity)
      _ = (aux_sym_2639 * r) ^ 2 := by ring
  calc _ ≤ √((aux_sym_2639 * r) ^ 2) := Real.sqrt_le_sqrt aux_sym_8200
    _ = aux_sym_2639 * r := Real.sqrt_sq (by positivity)

end aux_sym_10207.AuxNs1727
