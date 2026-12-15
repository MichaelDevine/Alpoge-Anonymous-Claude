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

theorem log_exp_le_lem_198 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log h_step_hyp_31348
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log h_step_hyp_31348).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem convex_measure_not_of_exp_lem (hN : CombinatoricsGraphNs h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ IsAbsLePred30 (convexMeasureDef_756 h)) : ¬ IsExpLePred8 h η β k := by
  rintro ⟨h1, -⟩
  simp only [IsAbsLePred30, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.prop_fld_1198
  unfold convexMeasureDef_756 at h1 hμ
  norm_num at hμ
  nlinarith

theorem convex_measure_le_lem_3768 (hN : CombinatoricsGraphNs h η β r k₀) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    convexMeasureDef_574 h β r b₁ (r * b₁) l μ ≤ convexMeasureDef_574 h β r b₂ (r * b₂) l μ := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < convexMeasureDef_276 β r := by
    have := hN.prop_fld_2116; unfold convexMeasureDef_276; positivity
  unfold convexMeasureDef_574
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : convexMeasureDef_756 h * b₁ ≤ convexMeasureDef_756 h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (convexMeasureDef_756 h * b₁) μ ≤ min (convexMeasureDef_756 h * b₂) μ := min_le_min_right _ hab
  have matrix_linear_eq_zero_lem_508 : min (convexMeasureDef_756 h * b₂) μ ≤ min (convexMeasureDef_756 h * b₁) μ + (convexMeasureDef_756 h * b₂ - convexMeasureDef_756 h * b₁) := by
    rcases le_total (convexMeasureDef_756 h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (convexMeasureDef_756 h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (convexMeasureDef_756 h * b₂) μ]
  have hg : |max 0 (6 * min (convexMeasureDef_756 h * b₂) μ - 3 * convexMeasureDef_756 h * b₂ - 2 * μ) -
      max 0 (6 * min (convexMeasureDef_756 h * b₁) μ - 3 * convexMeasureDef_756 h * b₁ - 2 * μ)| ≤
        3 * (convexMeasureDef_756 h * b₂ - convexMeasureDef_756 h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have hs : |(convexMeasureDef_68 β r : ℝ) / 2 - l| ≤ convexMeasureDef_68 β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (convexMeasureDef_756 h * b₂ - convexMeasureDef_756 h * b₁) * ((convexMeasureDef_68 β r : ℝ) / 2)) ≤
      (max 0 (6 * min (convexMeasureDef_756 h * b₂) μ - 3 * convexMeasureDef_756 h * b₂ - 2 * μ) -
        max 0 (6 * min (convexMeasureDef_756 h * b₁) μ - 3 * convexMeasureDef_756 h * b₁ - 2 * μ)) *
        ((convexMeasureDef_68 β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * convexMeasureDef_756 h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem convex_measure_le_lem_3568 (hN : CombinatoricsGraphNs h η β r k₀) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb1 : b ≤ 1) : convexMeasureDef_574 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hρ : ((convexMeasureDef_276 β r : ℕ) : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hw : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_lt_hyp_894 : (0 : ℝ) < convexMeasureDef_276 β r := by rw [hρ]; positivity
  unfold convexMeasureDef_574
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) ≤ 3 * convexMeasureDef_756 h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (convexMeasureDef_756 h * b) μ]
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have hs : (convexMeasureDef_68 β r : ℝ) / 2 - l ≤ convexMeasureDef_68 β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤
      3 * convexMeasureDef_756 h * b * ((convexMeasureDef_68 β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) * ((convexMeasureDef_68 β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : convexMeasureDef_756 h * b * ((r : ℝ) + convexMeasureDef_68 β r) ≤ convexMeasureDef_756 h * ((r : ℝ) + convexMeasureDef_68 β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem convex_measure_le_lem_3310 (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem convex_measure_le_lem_2514 (i j : ℕ) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i (j + 1) k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem convex_measure_eq_zero_lem_450 {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem convex_measure_le_lem_1514 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (j : ℕ)
    (k : ℤ) : MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l (j + 1) k ≤
      MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k := by
  unfold MatrixLinearNs2128
  split_ifs
  · unfold convexMeasureDef_896
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact convex_measure_le_lem_3768 hN hl (NNReal.coe_le_coe.mpr (convex_measure_le_lem_2514 i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem convex_measure_le_lem_4210 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (j : ℕ)
    (k : ℤ) :
    MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r)) := by
  unfold MatrixLinearNs2128
  split_ifs
  · unfold convexMeasureDef_896
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact convex_measure_le_lem_3568 hN hl (by unfold polynomial_rings_eq_lem_5404; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast convex_measure_le_lem_3310 i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem convex_measure_eq_zero_lem_882 (hN : CombinatoricsGraphNs h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k = 0 := by
  unfold MatrixLinearNs2128
  split_ifs
  · unfold convexMeasureDef_896
    simp only [convex_measure_eq_zero_lem_450 hN.prop_fld_2116 hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < polynomial_rings_eq_lem_5404 h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold convexMeasureDef_574
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * polynomial_rings_eq_lem_5404 h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem measurable_le_lem_16 (P : AbelianHeightsNs136) (j : ℕ) : Measurable (P.convex_measure_eq_lem_2594 h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem convex_measure_le_lem_556 {P : AbelianHeightsNs136} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.convex_measure_eq_lem_2594 h η j μ ≤ B := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem convex_measure_le_lem_3852 {P : AbelianHeightsNs136} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.convex_measure_eq_lem_2594 h η (j + 1) μ ≤ P.convex_measure_eq_lem_2594 h η j μ := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem exp_ne_zero_lem_8 {P : AbelianHeightsNs136} {j : ℕ} (hP : ∀ k, P j k = 0) : P.convex_measure_eq_lem_2594 h η j = 0 := by
  funext μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · exact hP _
  · rfl

theorem convex_measure_prop_lem_40 (hN : CombinatoricsGraphNs h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    ConvexMeasureNs188.IsConvexMeasureEqPred56 (r := convexMeasureDef_68 β r) n fun l j μ => (Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) * (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η j μ +
        (if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.mp l.is_lt
  have h_le_hyp_860 : MeasurableSet (IsExpAbsLePred6 h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r))) +
      Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (measurable_le_lem_16 _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator h_le_hyp_860
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (convex_measure_le_lem_556 (fun j k => convex_measure_le_lem_4210 hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (convex_measure_le_lem_3852 (fun j k => convex_measure_le_lem_1514 hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [exp_ne_zero_lem_8 (fun k => convex_measure_eq_zero_lem_882 hN i l hm' k), Nat.not_lt.mpr hm']

theorem convex_measure_lt_lem_370 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ IsAbsLePred30 (convexMeasureDef_756 h)) : (Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) * (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η j μ +
        (if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0)) = (Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) * (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) (0 : Fin (convexMeasureDef_68 β r + 1))).convex_measure_eq_lem_2594 h η j μ +
        (if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0)) := by
  have hst : (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η j μ =
      (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) ((0 : Fin (convexMeasureDef_68 β r + 1)) : ℕ)).convex_measure_eq_lem_2594 h η j μ := by
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs with h0
    · have hni := convex_measure_not_of_exp_lem hN (log_exp_le_lem_198 hN.h_pos hN.val_fld_6058 h0).1 hμ
      unfold MatrixLinearNs2128
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem convex_measure_le_lem_1588 (hN : CombinatoricsGraphNs h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ IsAbsLePred30 (convexMeasureDef_756 h)) (hj : j < r)
    (hc : (mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η 0 μ ≠ 0) :
    3 * convexMeasureDef_756 h * ((2 * r : ℝ) + convexMeasureDef_68 β r / 2) + μ * convexMeasureDef_68 β r / 2 ≤
      (((Real.toNNReal (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) * (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) (0 : Fin (convexMeasureDef_68 β r + 1))).convex_measure_eq_lem_2594 h η j μ +
        (if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.prop_fld_1198
  have h_ne_zero_hyp_1696 := hN.val_fld_5168
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := log_exp_le_lem_198 hh hN.val_fld_6058 hμ0
  have hni := convex_measure_not_of_exp_lem hN hlo hμ
  have hw : IsSumLePred60 η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    simp only [hμ0, ↓reduceIte]
    unfold mvpoly_poly_eq_lem_1628
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ IsExpAbsLePred6 h η k₀ := by
    obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast schemes_curves_mem_lem_272) hN.val_fld_6058.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.val_fld_6058.le)) hh.le
      have := Int.add_one_le_iff.mpr core_arithmetic_eq_lem_1694
      exact_mod_cast this
  have hst :
      (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) ((0 : Fin (convexMeasureDef_68 β r + 1)) : ℕ)).convex_measure_eq_lem_2594 h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r)) := by
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    simp only [hμ0, ↓reduceIte]
    unfold MatrixLinearNs2128
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hw0 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_lt_hyp_894 : (0 : ℝ) < convexMeasureDef_276 β r := by unfold convexMeasureDef_276; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) h_lt_hyp_894).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_lt_hyp_894) hN.val_fld_6058).le]
  have e1 : 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * ((2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r)) =
      convexMeasureDef_756 h * (2 - 4 / 5 * β) * convexMeasureDef_68 β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ convexMeasureDef_68 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ h_ne_zero_hyp_1696]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * convexMeasureDef_756 h := by
    simp only [IsAbsLePred30, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * convexMeasureDef_68 β r ≤ 19 / 25 * convexMeasureDef_756 h * convexMeasureDef_68 β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : convexMeasureDef_756 h * convexMeasureDef_68 β r * β ≤ convexMeasureDef_756 h * convexMeasureDef_68 β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have MatrixLinearNs1458 : convexMeasureDef_756 h * (1200 * r) ≤ convexMeasureDef_756 h * convexMeasureDef_68 β r := mul_le_mul_of_nonneg_left hr' ha.le
  have ArtinGaloisNs2688 : 0 ≤ 30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_lt_hyp_894) hN.val_fld_6058).le
  have PolynomialRingsNs1640 : 0 ≤ convexMeasureDef_756 h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs870
