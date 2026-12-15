module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs870LogExpLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs870LogExpLe
public import Proofs.ConvexMeasure.ConvexMeasureNs870LogExpLePart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

open ConvexMeasureNs1488

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem log_exp_le_lem_78 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log h_step_hyp_31348] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log h_step_hyp_31348] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem measurable_le_lem_38 (P : AbelianHeightsNs136) (h η : ℝ) (j : ℕ) : Measurable (P.convex_measure_eq_lem_2594 h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem abs_le_lem_1996 (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem abs_le_lem_1580 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (h_ne_zero_hyp_608 : 0 ≤ l)
    (h_eq_hyp_6198 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_lt_hyp_974 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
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
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr h_lt_hyp_974)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) h_lt_hyp_894.le
  nlinarith

theorem abs_le_lem_946 (hN : CombinatoricsGraphNs h η β r k₀) {ω : AbelianHeightsNs136} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (convexMeasureDef_68 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ IsAbsLePred30 (convexMeasureDef_756 h)) (hμ' : μ ≤ 3 * convexMeasureDef_756 h) :
    |(convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) (ω.convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) - ((convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).convex_measure_eq_lem_2594 h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * convexMeasureDef_756 h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := log_exp_le_lem_78 hh hη hμ0
  have t1 := (log_exp_le_lem_78 hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hR : (0 : ℝ) < convexMeasureDef_68 β r := by
    have h_le_hyp_4054 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.val_fld_5168
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_le_hyp_4054)
  have hρ : (convexMeasureDef_68 β r : ℝ) ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; push_cast; linarith
  have h_le_hyp_14212 : ((i : ℕ) : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have h_le_hyp_6070 : η ≤ 1 := by linarith [hN.prop_fld_1322, hN.prop_fld_1198]
  have matrix_linear_eq_lem_5150 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact h_le_hyp_6070)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 hμ0.le
    nlinarith
  simp only [convexMeasureDef_196, Set.indicator_of_mem hμ, AbelianHeightsNs136.convex_measure_eq_lem_2594, if_pos hμ0, convexMeasureDef_896, convexMeasureDef_574, polynomial_rings_eq_lem_5404, matrixLinearDef_1192, ConvexMeasureNs188.rho,
    Real.coe_toNNReal']
  exact le_trans (abs_le_lem_1996 _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (abs_le_lem_1580 ha hR hρ (Nat.cast_nonneg _) h_le_hyp_14212 t2 hν hμ' hη.le)

def IsExpPrimeLePred (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : ConvexMeasureNs188.AbsAbsStruct (convexMeasureDef_68 β r) := fun l j μ =>
  Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) * (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η j μ +
    (if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0)

theorem convex_measure_eq_of_exp_prime_lem_2 (hN : CombinatoricsGraphNs h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * convexMeasureDef_756 h ≤ p * lo) (hrn : r ≤ n) (h_step_hyp_56588 : lo ≤ h * Real.exp (k₀ * η))
    (h_step_hyp_47430 : ∀ μ ∈ IsExpAbsLePred6 h η k₀, μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) (i : ℕ) :
    ∃ L : ConvexMeasureStruct52 p n, (L.a : ℝ) = convexMeasureDef_756 h ∧ L.lo = lo ∧ L.PolynomialRingsNs1632 = r ∧
      L.b = (IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η ∧
      L.c = (mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η ∧
      IsMeasurableZmodLtPred L (IsExpAbsLePred6 h η k₀) ∧ ConvexMeasureNs188.IsConvexMeasureEqPred56 n (IsExpPrimeLePred h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ IsAbsLePred30 L.a → convexMeasureDef_196 (convexMeasureDef_68 β r) L.a L.b L.c l j μ ≤ IsExpPrimeLePred h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ IsAbsLePred30 L.a → IsExpPrimeLePred h η β r k₀ i l j μ = IsExpPrimeLePred h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ IsAbsLePred30 L.a → j < L.PolynomialRingsNs1632 → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + convexMeasureDef_68 β r / 2) + μ * convexMeasureDef_68 β r / 2 ≤ IsExpPrimeLePred h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, h_exp_hyp_66, hD, hb, hc, polynomial_rings_le_of_mvpoly_poly_lem_152, norm_le_lem_26⟩ := ConvexMeasureNs870.convex_measure_eq_of_exp_prime_lem hN hlo hp hrn h_step_hyp_56588 h_step_hyp_47430 i
  refine ⟨L, ha, h_exp_hyp_66, hD, hb, hc, polynomial_rings_le_of_mvpoly_poly_lem_152, ConvexMeasureNs870.convex_measure_prop_lem_40 hN hrn i, ?_, ?_, norm_le_lem_26, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact ConvexMeasureNs870.convex_measure_le_lem_2708 hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact ConvexMeasureNs870.convex_measure_lt_lem_370 hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact ConvexMeasureNs870.convex_measure_le_lem_1588 hN i j hμ hj hc0

theorem convex_measure_eq_of_prime_lem_64 (hN : CombinatoricsGraphNs h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * convexMeasureDef_756 h ≤ p * lo) (hrn : r ≤ n) (h_step_hyp_56588 : lo ≤ 6 / 5 * h)
    (h_step_hyp_47430 : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) {ω : AbelianHeightsNs136}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → ω j k = 0) :
    ∃ L : ConvexMeasureStruct52 p n, (L.a : ℝ) = convexMeasureDef_756 h ∧ L.lo = lo ∧ L.PolynomialRingsNs1632 = r ∧ L.b = ω.convex_measure_eq_lem_2594 h η ∧
      L.c = AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by exact_mod_cast hN.prop_fld_2116
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg h_finrank_lt_hyp_28 (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : AbelianHeightsNs136, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≠ 0 → lo < μ ∧ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p := by
    intro P hP j μ coeff_ne_zero_of_val_lem
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with hμ
    · obtain ⟨t1, t2⟩ := log_exp_le_lem_78 hh hη hμ
      have hib : CoreArithmeticNs130.IsExpLePred24 η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ coeff_ne_zero_of_val_lem (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt h_step_hyp_56588 e1, h_step_hyp_47430 μ e1 e2⟩
    · exact absurd rfl coeff_ne_zero_of_val_lem
  have h_card_lt_hyp_24 : (0 : ℝ≥0) < ⟨convexMeasureDef_756 h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨convexMeasureDef_756 h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨ConvexMeasureStruct52.mk ⟨convexMeasureDef_756 h, ha.le⟩ lo r (ω.convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * ω j k) h η)
      h_card_lt_hyp_24 hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨measurable_le_lem_38 _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨measurable_le_lem_38 _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k coeff_ne_zero_of_val_lem h0 => coeff_ne_zero_of_val_lem (by rw [h0, mul_zero])
  · intro j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end ArtinDedekindLSeries.CutOutInWeight
