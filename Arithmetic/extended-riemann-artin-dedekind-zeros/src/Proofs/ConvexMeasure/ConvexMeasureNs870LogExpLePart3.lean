module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs870

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ConvexMeasureNs1488

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}


private theorem log_exp_le_lem_198 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set t := Real.log (μ / h) / η with ht
  have h1 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by push_cast; linarith [Int.ceil_lt_add_one t]
  have h2 : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith [Int.le_ceil t]
  have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
  have ht' : t * η = Real.log (μ / h) := by rw [ht, div_mul_cancel₀ _ hη.ne']
  have matrix_linear_eq_lem_5150 : h * Real.exp (t * η) = μ := by
    rw [ht', Real.exp_log h_step_hyp_31348]; field_simp
  constructor
  · rw [← matrix_linear_eq_lem_5150]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h1 hη)) hh
  · conv_lhs => rw [← matrix_linear_eq_lem_5150]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hη.le)) hh.le

private theorem exp_le_lem_144 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1) : Real.exp η ≤ 1 + 2 * η := by
  have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact h_le_hyp_6070)
  rw [abs_of_pos hη] at this
  linarith [le_abs_self (Real.exp η - 1)]

private theorem matrix_linear_mem_lem_464 {h η μ : ℝ} {k₀ k : ℤ} (hh : 0 < h) (hη : 0 < η) (hk₀ : k₀ ≤ k)
    (h_le_hyp_464 : k + 1 ≤ logDef_50 η) (t1 : h * Real.exp (k * η) < μ) (t2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ IsExpAbsLePred6 h η k₀ := by
  have e1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk₀
  have e2 : (k : ℝ) + 1 ≤ logDef_50 η := by exact_mod_cast h_le_hyp_464
  refine ⟨lt_of_le_of_lt ?_ t1, le_trans t2 ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e1 hη.le)) hh.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e2 hη.le)) hh.le

private theorem convex_measure_le_lem_1994 {h η β : ℝ} {k : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (h_le_hyp_2972 : β ≤ 1 / 20)
    (h_integrable_hyp_130 : IsExpLePred8 h η β k) : 0 ≤ k ∧ k + 1 ≤ logDef_50 η := by
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := h_integrable_hyp_130
  unfold convexMeasureDef_756 at core_arithmetic_le_lem_4728
  unfold convexMeasureDef_756 polynomial_rings_eq_lem_5404 at core_arithmetic_le_lem_2850
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · have hlt : Real.exp ((k + 1) * η) < 2 := by nlinarith
    have diff_on_diff_exists_lem_8 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hlt
    have hc : ((k : ℝ) + 1) < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact diff_on_diff_exists_lem_8
    have norm_le_lem_26 := lt_of_lt_of_le hc (Int.le_ceil (Real.log 2 / η))
    unfold logDef_50
    have hc3 : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by push_cast; exact norm_le_lem_26
    exact (Int.cast_lt.mp hc3).le

private theorem abs_le_lem_698 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (h_ne_zero_hyp_608 : 0 ≤ l)
    (h_eq_hyp_6198 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_lt_hyp_974 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 *
          max ((3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l)) /
            (3 * a * ρ)) 0 +
        max (30 * a * ρ * η) 0 := by
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  set X' := 3 * a * (c + R * b / 2) + g₂ * (R / 2 - l) with hX'
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have matrix_linear_eq_zero_lem_508 : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : (g₁ - g₂) * (R / 2 - l) ≤ 30 * a * ρ * η := by
    have h1 : (g₁ - g₂) * (R / 2 - l) ≤ |g₁ - g₂| * |R / 2 - l| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
      mul_le_mul hg hl (abs_nonneg _) (by linarith)
    have h3 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : η * μ * R ≤ η * (3 * a) * ρ :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_lt_hyp_974 hη) hρ hR.le (by positivity)
    have h5 : 0 ≤ a * ρ * η := by positivity
    nlinarith
  have h_eq_hyp_1326 : 3 * a * (c + R * b / 2) + g₁ * (R / 2 - l) ≤ X' + 30 * a * ρ * η := by
    rw [hX']; nlinarith
  have hA : X' ≤ max (3 * a * ρ) 0 * max (X' / (3 * a * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc X' = 3 * a * ρ * (X' / (3 * a * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max (X' / (3 * a * ρ)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 30 * a * ρ * η ≤ max (30 * a * ρ * η) 0 := le_max_left _ _
  linarith

private theorem convex_measure_le_lem_1902 {a b hE e em μ β η : ℝ} (ha : 0 < a) (hb : b = 1) (hee : e * em = 1)
    (he : e ≤ 1 + 2 * η) (hem : 1 - η ≤ em) (h_ne_zero_hyp_598 : 0 < em) (hβ : 0 < β) (h_le_hyp_2972 : β ≤ 1 / 20)
    (hη : 0 < η) (h_le_hyp_5230 : η ≤ β / 100) (t1 : hE < μ) (t2 : μ ≤ hE * e)
    (hoff : hE < a * (1 - β) ∨ a * (1 + β) < hE * e) :
    max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η) := by
  subst hb
  have hpos : 0 ≤ a * (1 - 2 * β + 4 * η) := mul_nonneg ha.le (by linarith)
  refine max_le hpos ?_
  rcases hoff with hA | hB
  · have artin_galois_exists_of_submodule_matrix_lem : min (a * 1) μ ≤ μ := min_le_right _ _
    have he0 : 0 ≤ e := by nlinarith
    have h1 : hE * e ≤ a * (1 - β) * e := mul_le_mul_of_nonneg_right hA.le he0
    have h2 : a * (1 - β) * e ≤ a * (1 - β) * (1 + 2 * η) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith
  · have artin_galois_exists_of_submodule_matrix_lem : min (a * 1) μ ≤ a * 1 := min_le_left _ _
    have h1 : a * (1 + β) * em ≤ hE * e * em := mul_le_mul_of_nonneg_right hB.le h_ne_zero_hyp_598.le
    have h_eq_hyp_8490 : hE * e * em = hE := by rw [mul_assoc, hee, mul_one]
    have h2 : a * (1 + β) * (1 - η) ≤ a * (1 + β) * em :=
      mul_le_mul_of_nonneg_left hem (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith

private theorem exp_le_lem_156 {a b c μ R l ρ r η β : ℝ} (ha : 0 < a) (hb : b = 1) (hR : 0 < R) (hρ : R ≤ ρ)
    (h_ne_zero_hyp_608 : 0 ≤ l) (hc : c ≤ 2 * r) (hβ : 0 < β) (h_le_hyp_5230 : η ≤ β / 100)
    (h_prod_mem_hyp_30 : 60 * r ≤ β * R) (hg : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η)) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 + max (30 * a * ρ * η) 0 := by
  subst hb
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g := max 0 (6 * min (a * 1) μ - 3 * a * 1 - 2 * μ) with hgd
  have hg0 : 0 ≤ g := le_max_left _ _
  have hA : (2 - 4 / 5 * β) * a * R ≤ max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc (2 - 4 / 5 * β) * a * R = 3 * a * ρ * ((2 - 4 / 5 * β) * R / (3 * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 0 ≤ max (30 * a * ρ * η) 0 := le_max_right _ _
  have h1 : g * (R / 2 - l) ≤ g * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) hg0
  have h2 : g * (R / 2) ≤ a * (1 - 2 * β + 4 * η) * (R / 2) := mul_le_mul_of_nonneg_right hg (by linarith)
  have h3 : 3 * a * c ≤ 3 * a * (2 * r) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h4 : a * (60 * r) ≤ a * (β * R) := mul_le_mul_of_nonneg_left h_prod_mem_hyp_30 ha.le
  have h5 : a * (η * R) ≤ a * (β / 100 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_5230 hR.le) ha.le
  have core_arithmetic_eq_lem_23628 : 0 ≤ a * (β * R) := by positivity
  nlinarith

private theorem convex_measure_le_lem_1048 {a R t μ : ℝ} (X : ℝ≥0) (hμ : 0 < μ) :
    3 * a * (((0 : ℝ≥0) : ℝ) + R * ((0 : ℝ≥0) : ℝ) / 2) +
      max 0 (6 * min (a * ((0 : ℝ≥0) : ℝ)) μ - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) * t ≤ (X : ℝ) := by
  have hm : min (a * ((0 : ℝ≥0) : ℝ)) μ = 0 := by rw [NNReal.coe_zero, mul_zero]; exact min_eq_left hμ.le
  have hx : max (0 : ℝ) (6 * 0 - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) = 0 := by
    rw [NNReal.coe_zero]; exact max_eq_left (by linarith)
  rw [hm, hx, NNReal.coe_zero]
  simp only [mul_zero, zero_add, zero_div, zero_mul]
  exact X.2

theorem convex_measure_le_lem_2708 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ IsAbsLePred30 (convexMeasureDef_756 h)) :
    convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η)
            ((mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η) l j μ ≤ (Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) * (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η j μ +
            (if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0)) := by
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have hβ := hN.val_fld_5168
  have h_le_hyp_2972 := hN.prop_fld_1198
  have h_le_hyp_5230 := hN.prop_fld_1322
  have h_step_hyp_23764 : 0.76 * convexMeasureDef_756 h ≤ μ := hμ
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) h_step_hyp_23764
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hR : (0 : ℝ) < convexMeasureDef_68 β r := by
    have h_le_hyp_4054 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hβ
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_le_hyp_4054)
  have hρ : (convexMeasureDef_68 β r : ℝ) ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; push_cast; linarith
  have h_eq_hyp_6198 : ((l : ℕ) : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast Nat.lt_succ_iff.mp l.2
  have h_prod_mem_hyp_30 : 60 * (r : ℝ) ≤ β * convexMeasureDef_68 β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold convexMeasureDef_68; linarith
  have h_le_hyp_6070 : η ≤ 1 := by linarith
  obtain ⟨t1, t2⟩ := log_exp_le_lem_198 hh hη hμ0
  simp only [convexMeasureDef_196, Set.indicator_of_mem hμ, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ0, ↓reduceIte, matrixLinearDef_1192, ConvexMeasureNs188.rho]
  generalize ⌈Real.log (μ / h) / η⌉ - 1 = k at t1 t2 ⊢
  rw [Real.toNNReal_le_iff_le_coe]
  have complexAnalyticDef_42 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]; ring_nf
  by_cases h_integrable_hyp_130 : IsExpLePred8 h η β k
  · obtain ⟨core_arithmetic_exists_lem_758, h_le_hyp_464⟩ := convex_measure_le_lem_1994 hh hη hβ h_le_hyp_2972 h_integrable_hyp_130
    simp only [IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628, MatrixLinearNs2128, h_integrable_hyp_130, ↓reduceIte]
    by_cases hj : j < r
    · rw [Set.indicator_of_mem (matrix_linear_mem_lem_464 hh hη (le_trans hN.prop_fld_1722 core_arithmetic_exists_lem_758) h_le_hyp_464 t1 t2)]
      simp only [hj, ↓reduceIte, convexMeasureDef_896, convexMeasureDef_574, polynomial_rings_eq_lem_5404, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal']
      have h_le_hyp_9576 : μ ≤ 3 * convexMeasureDef_756 h := by
        have := h_integrable_hyp_130.2; unfold polynomial_rings_eq_lem_5404 at this; nlinarith
      have hν : h * Real.exp ((k + 1) * η) - μ ≤ 2 * η * μ := by
        rw [complexAnalyticDef_42]
        have := exp_le_lem_144 hη h_le_hyp_6070
        nlinarith [Real.exp_pos η, Real.exp_pos (k * η)]
      exact abs_le_lem_698 ha hR hρ (Nat.cast_nonneg _) h_eq_hyp_6198 t2 hν h_le_hyp_9576 hη.le
    · have hω : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
        have schemes_curves_mem_lem_272 : k < ⌈Real.log 2 / η⌉ := by unfold logDef_50 at h_le_hyp_464; omega
        unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
        simp only [core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272, and_self, ↓reduceIte, Real.toNNReal_eq_zero]
        have h_le_hyp_10940 : (r : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
        have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        linarith
      rw [hω, mul_zero]
      exact convex_measure_le_lem_1048 _ hμ0
  · simp only [IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628, MatrixLinearNs2128, h_integrable_hyp_130, ↓reduceIte]
    by_cases hW : IsSumLePred60 η k₀ k
    · by_cases hj : j < r
      · rw [Set.indicator_of_mem (matrix_linear_mem_lem_464 hh hη hW.1 (by have := hW.2; omega) t1 t2)]
        simp only [hW, hj, ↓reduceIte, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal', NNReal.coe_natCast]
        have hg := convex_measure_le_lem_1902 (a := convexMeasureDef_756 h) (b := ((1 : ℝ≥0) : ℝ)) (hE := h * Real.exp (k * η))
          (e := Real.exp η) (em := Real.exp (-η)) (μ := μ) ha NNReal.coe_one
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (exp_le_lem_144 hη h_le_hyp_6070)
          (by linarith [Real.add_one_le_exp (-η)]) (Real.exp_pos _) hβ h_le_hyp_2972 hη h_le_hyp_5230 t1
          (by rw [mul_assoc, ← complexAnalyticDef_42]; exact t2)
          (by
            unfold IsExpLePred8 polynomial_rings_eq_lem_5404 at h_integrable_hyp_130
            rw [mul_assoc, ← complexAnalyticDef_42]
            by_contra hc
            push Not at hc
            exact h_integrable_hyp_130 ⟨hc.1, hc.2⟩)
        have hc : (((2 * r - j : ℕ) : ℝ)) ≤ 2 * r := by
          have := Nat.sub_le (2 * r) j
          exact_mod_cast this
        exact exp_le_lem_156 ha NNReal.coe_one hR hρ (Nat.cast_nonneg _) hc hβ h_le_hyp_5230 h_prod_mem_hyp_30 hg
      · simp only [hW, hj, ↓reduceIte]
        exact convex_measure_le_lem_1048 _ hμ0
    · simp only [hW, ↓reduceIte]
      exact convex_measure_le_lem_1048 _ hμ0

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs870
