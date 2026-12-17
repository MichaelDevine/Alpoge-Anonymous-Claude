module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Metric.DistNnreal4
public import Proofs.Ideal.IdealRingHomNnrealEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4432
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_dist_lem_17 (E : AuxNs3964 L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.aux_sym_181 = 0) (hu : u.aux_sym_181 = 0)
    (aux_sym_6589 : v.aux_sym_181 = 0) (hu' : u'.aux_sym_181 = 0) {ε : ℝ} (hwn : aux_sym_2804 w ≤ E.Z) (h_step_48820 : aux_sym_2804 v ≤ E.Z)
    (h_step_23599 : aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ aux_sym_6129 u v) (hwv : -ε ≤ aux_sym_6129 w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.aux_sym_344 (E.A • u)) ≤ E.S.b w (E.S.aux_sym_344 (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold AuxNs3964.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_step_28654 : (E.A • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have h_step_51707 : (E.A • v).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, aux_sym_6589, mul_zero]
  have h_step_25950 : (E.A • u').aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu', mul_zero]
  have h_step_3692 : (E.A • u ⊞₂ E.A • v).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, h_step_28654, h_step_51707, add_zero]
  have h1 := aux_sym_10207.AuxNs2966.aux_le_lem_6418 E.S.res hw h_step_28654 h_step_51707
  have h2 := aux_sym_9833.dist_le_lem_189 E.S.aux_sym_195 hw hw h_step_3692 h_step_25950
  rw [dist_self, zero_mul, add_zero, ← aux_sym_10020.aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem] at h2
  have h_step_36076 : (E.S.res.auxDef_6224 (E.A • u)).aux_sym_2728 = E.A • E.S.aux_sym_27 u := by
    rw [aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_9833.aux_eq_lem_12444]
    rw [aux_sym_6440.aux_sym_1080, (aux_sym_9833.Field.aux_sym_5890.aux_eq_lem_3563 _ u).1, hu, mul_zero]
  have hrv : (E.S.res.auxDef_6224 (E.A • v)).aux_sym_2728 = E.A • E.S.aux_sym_27 v := by
    rw [aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_9833.aux_eq_lem_12444]
    rw [aux_sym_6440.aux_sym_1080, (aux_sym_9833.Field.aux_sym_5890.aux_eq_lem_3563 _ v).1, aux_sym_6589, mul_zero]
  rw [h_step_36076, hrv, aux_sym_10020.aux_sym_3973, aux_sym_10020.aux_sym_3973, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_eq_lem_14871, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set aux_sym_10749 : ℝ := E.Z ^ k with h_step_16076
  set zp : ℝ := E.Z ^ (2 * k + 6) with h_step_4460
  have h_step_43049 : 1 ≤ aux_sym_10749 := one_le_pow₀ (by linarith)
  have h_step_2415 : zp = aux_sym_10749 ^ 2 * E.Z ^ 6 := by
    rw [h_step_4460, h_step_16076, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) aux_sym_5944 2
  have h_step_25298 : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) aux_sym_5944 4
  have h_step_7556 : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) aux_sym_5944 5
  have h_step_45699 : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos h_step_1054 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have h_step_1067 : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_step_25298 (pow_pos h_step_1054 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have aux_sym_1266 : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_step_7556 h_step_1054.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have h_step_5080 := mul_le_mul_of_nonneg_right h_step_43049 (pow_pos h_step_1054 6).le
  have h_step_11606 : 0 < zp := by positivity
  have h_step_49950 : 0 < zp⁻¹ := inv_pos.2 h_step_11606
  have h_step_29781 : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ h_step_11606]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have h_step_33930 : 0 ≤ aux_sym_2804 w := aux_sym_10020.aux_sym_6881 w
  have h_step_34818 : 0 ≤ aux_sym_2804 v := aux_sym_10020.aux_sym_6881 v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 v) - a * a * aux_sym_6129 u v + 2 * (a * aux_sym_2804 v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left h_step_23599 (by positivity)
    have e2 : -(a * a * aux_sym_6129 u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have aux_sym_7858 : a * aux_sym_2804 v ≤ a * E.Z := mul_le_mul_of_nonneg_left h_step_48820 ha0.le
    linarith
  have aux_sym_8433 : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have aux_sym_755 : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) h_step_29781
      have aux_sym_6595 : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : aux_sym_2804 w * Real.sqrt D ≤ E.g.β * aux_sym_10749⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * aux_sym_10749⁻¹ / 2 := by positivity
    have h_step_37703 : aux_sym_2804 w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_step_1054.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine h_step_37703.trans ?_
    rw [show E.g.β * aux_sym_10749⁻¹ / 2 = Real.sqrt ((E.g.β * aux_sym_10749⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (aux_sym_8433.trans ?_)
    rw [h_step_2415]
    have h_step_17484 : 0 < aux_sym_10749 := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((aux_sym_10749 ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (aux_sym_10749 ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (aux_sym_10749 ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (aux_sym_10749 ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have aux_sym_2961 : a * ε ≤ E.g.β * aux_sym_10749⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, h_step_2415]
    have h_step_17484 : 0 < aux_sym_10749 := by linarith
    rw [show E.g.β * E.Z * (aux_sym_10749 ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * aux_sym_10749⁻¹ * (E.Z / (aux_sym_10749 * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * aux_sym_10749⁻¹ / 4 = E.g.β * aux_sym_10749⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have aux_sym_7560 : aux_sym_2804 w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * aux_sym_10749⁻¹ / 4 := by
    have : aux_sym_2804 w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) h_step_1054.le
    refine this.trans ?_
    rw [ha, h_step_2415]
    have h_step_17484 : 0 < aux_sym_10749 := by linarith
    rw [show E.Z * (E.g.β * E.Z * (aux_sym_10749 ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * aux_sym_10749⁻¹ * (E.Z ^ 2 / (aux_sym_10749 * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * aux_sym_10749⁻¹ / 4 = E.g.β * aux_sym_10749⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_step_33943 : -(a * aux_sym_6129 w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have h_step_48525 : E.S.b w (E.S.aux_sym_344 (E.A • u)) + a * aux_sym_6129 w v - aux_sym_2804 w * Real.sqrt D ≤
      E.S.b w (E.S.aux_sym_344 (E.A • (u ⊞₂ v))) := by
    rw [aux_sym_10020.aux_sym_7451]; exact h1
  have h2' : E.S.b w (E.S.aux_sym_344 (E.A • (u ⊞₂ v))) - E.S.b w (E.S.aux_sym_344 (E.A • u')) ≤
      aux_sym_2804 w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [h_step_48525, h2', hsq, aux_sym_2961, aux_sym_7560, h_step_33943]

end aux_sym_10207.AuxNs3964.AuxNs4432

end
