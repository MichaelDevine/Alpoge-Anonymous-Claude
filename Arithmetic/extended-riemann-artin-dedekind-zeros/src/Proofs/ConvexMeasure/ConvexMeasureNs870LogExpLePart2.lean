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

private theorem log_eq_lem_182 (P : AbelianHeightsNs136) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.convex_measure_eq_lem_2594 h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594; rw [ite_eq_left hμ]

private theorem convex_measure_exists_lem_524 (P : AbelianHeightsNs136) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.convex_measure_eq_lem_2594 h η j μ = 0 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem convex_measure_le_lem_556 (P : AbelianHeightsNs136) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.convex_measure_eq_lem_2594 h η j μ ≤ B := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem convex_measure_prop_lem_1270 (P : AbelianHeightsNs136) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    AnalyticZeroFree.ConvexMeasureNs1910 m (P.convex_measure_eq_lem_2594 h η) := by
  refine ⟨measurable_le_lem_38 P h η, ⟨B, convex_measure_le_lem_556 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem exp_le_lem_594 (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem convex_measure_iff_of_exp_lem (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ IsExpAbsLePred6 h η k₀ ↔ IsSumLePred60 η k₀ k := by
  unfold IsExpAbsLePred6 IsSumLePred60
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [exp_le_lem_594 hh hη hk']
    · by_contra hk
      have hk' : (logDef_50 η : ℝ) ≤ k := by exact_mod_cast (by omega : logDef_50 η ≤ k)
      linarith [exp_le_lem_594 hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [exp_le_lem_594 hh hη this]
    · have : (k : ℝ) + 1 ≤ logDef_50 η := by exact_mod_cast (by omega : k + 1 ≤ logDef_50 η)
      linarith [exp_le_lem_594 hh hη this]

private theorem convex_measure_le_lem_3310 (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem convex_measure_eq_zero_lem_832 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem convex_measure_le_lem_90 (i j : ℕ) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i (j + 1) k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem convex_measure_prop_lem_558 (hN : CombinatoricsGraphNs h η β r k₀) (i j : ℕ) {k : ℤ} (hk : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≠ 0) :
    IsSumLePred60 η k₀ k := by
  have hE : 0 < logDef_50 η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.val_fld_6058)
  have := hN.prop_fld_1722
  unfold CoreArithmeticNs130.primePrimeDef_36 at hk
  unfold IsSumLePred60
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem convex_measure_lt_lem_330 (hN : CombinatoricsGraphNs h η β r k₀) {k : ℤ} (hk : IsExpLePred8 h η β k) : 0 < k ∧ k < logDef_50 η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have hβ := hN.prop_fld_1198
  have h_ne_zero_hyp_1696 := hN.val_fld_5168
  unfold convexMeasureDef_756 at h1 h2
  unfold polynomial_rings_eq_lem_5404 at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have matrix_linear_eq_lem_9940 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have matrix_linear_eq_lem_662 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_8308 : (k : ℝ) + 1 < (logDef_50 η : ℝ) := lt_of_lt_of_le matrix_linear_eq_lem_662 (Int.le_ceil _)
  have core_arithmetic_eq_lem_18972 : k + 1 < logDef_50 η := by exact_mod_cast matrix_linear_eq_lem_8308
  have h_eq_hyp_5750 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast h_eq_hyp_5750, by omega⟩

private theorem convex_measure_le_lem_2200 {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem convex_measure_le_lem_2246 (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    CoreArithmeticNs130.artinGaloisDef_26 r i j k + (r : ℝ≥0) * CoreArithmeticNs130.artinGaloisDef_26 r i (j + 1) k ≤ (r : ℝ≥0) * CoreArithmeticNs130.artinGaloisDef_26 r i j k := by
  unfold CoreArithmeticNs130.artinGaloisDef_26
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine convex_measure_le_lem_2200 hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem abs_le_lem_70 (i j : ℕ) (k : ℤ) : IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k ≤ 1 := by
  unfold IsConvexMeasureLtPred50
  split_ifs <;> first
      | exact convex_measure_le_lem_3310 i j k
      | exact le_refl _
      | exact zero_le

private theorem convex_measure_le_lem_1698 (i j : ℕ) (k : ℤ) :
    mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold mvpoly_poly_eq_lem_1628
  split_ifs
  · calc (r : ℝ≥0) * CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (convex_measure_le_lem_3310 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem convex_measure_eq_zero_lem_386 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k = 0 := by
  unfold IsConvexMeasureLtPred50
  split_ifs <;> first
      | rfl
      | exact convex_measure_eq_zero_lem_832 hr i hj k
      | (exfalso; omega)

private theorem convex_measure_eq_zero_lem_224 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k = 0 := by
  unfold mvpoly_poly_eq_lem_1628
  split_ifs <;> first
      | rfl
      | rw [convex_measure_eq_zero_lem_832 hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem convex_measure_le_lem_1668 (i j : ℕ) (k : ℤ) :
    IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) (j + 1) k ≤ IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k := by
  unfold IsConvexMeasureLtPred50
  split_ifs <;> first
      | exact convex_measure_le_lem_90 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem convex_measure_le_lem_4070 (i j : ℕ) (k : ℤ) :
    mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) (j + 1) k ≤ mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k := by
  unfold mvpoly_poly_eq_lem_1628
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (convex_measure_le_lem_90 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem convex_measure_prop_lem_1354 (hN : CombinatoricsGraphNs h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k ≠ 0) : IsSumLePred60 η k₀ k := by
  unfold IsConvexMeasureLtPred50 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact convex_measure_prop_lem_558 hN i j hk
      | assumption

private theorem convex_measure_prop_lem_178 (hN : CombinatoricsGraphNs h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k ≠ 0) : IsSumLePred60 η k₀ k := by
  unfold mvpoly_poly_eq_lem_1628 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact convex_measure_prop_lem_558 hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem convex_measure_le_lem_1434 (hN : CombinatoricsGraphNs h η β r k₀) (i j : ℕ) (k : ℤ) :
    IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k + mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) (j + 1) k ≤
      mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k := by
  unfold IsConvexMeasureLtPred50 mvpoly_poly_eq_lem_1628
  by_cases hI : IsExpLePred8 h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := convex_measure_lt_lem_330 hN hI
    have e : ∀ m, CoreArithmeticNs130.primePrimeDef_36 r η k₀ i m k = CoreArithmeticNs130.artinGaloisDef_26 r i m k := fun m => by
      unfold CoreArithmeticNs130.primePrimeDef_36; rw [ite_eq_left ⟨core_arithmetic_exists_lem_758.le, schemes_curves_mem_lem_272⟩]
    simp only [e]
    exact convex_measure_le_lem_2246 hN.prop_fld_2116 i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem convex_measure_lt_of_exp_lem_2 (hN : CombinatoricsGraphNs h η β r k₀) {lo : ℝ} {p : ℕ}
    (h_step_hyp_56588 : lo ≤ h * Real.exp (k₀ * η))
    (h_step_hyp_47430 : ∀ μ ∈ IsExpAbsLePred6 h η k₀, μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) (P : AbelianHeightsNs136)
    (hP : ∀ j k, P j k ≠ 0 → IsSumLePred60 η k₀ k)
    (j : ℕ) (μ : ℝ) (coeff_ne_zero_of_val_lem : P.convex_measure_eq_lem_2594 h η j μ ≠ 0) : lo < μ ∧ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact coeff_ne_zero_of_val_lem (convex_measure_exists_lem_524 P (not_lt.mp hc) j)
  rw [log_eq_lem_182 P hμ] at coeff_ne_zero_of_val_lem
  obtain ⟨t1, t2⟩ := log_exp_le_lem_78 hN.h_pos hN.val_fld_6058 hμ
  have hw : μ ∈ IsExpAbsLePred6 h η k₀ := (convex_measure_iff_of_exp_lem hN.h_pos hN.val_fld_6058 t1 t2).mpr (hP _ _ coeff_ne_zero_of_val_lem)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt h_step_hyp_56588 hw1, h_step_hyp_47430 μ hw⟩

theorem convex_measure_eq_of_exp_prime_lem (hN : CombinatoricsGraphNs h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * convexMeasureDef_756 h ≤ p * lo) (hrn : r ≤ n) (h_step_hyp_56588 : lo ≤ h * Real.exp (k₀ * η))
    (h_step_hyp_47430 : ∀ μ ∈ IsExpAbsLePred6 h η k₀, μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) (i : ℕ) :
    ∃ L : ConvexMeasureStruct52 p n, (L.a : ℝ) = convexMeasureDef_756 h ∧ L.lo = lo ∧ L.PolynomialRingsNs1632 = r ∧
      L.b = (IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η ∧
      L.c = (mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η ∧
      IsMeasurableZmodLtPred L (IsExpAbsLePred6 h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have hr : 0 < r := hN.prop_fld_2116
  have ha0 : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hac : (((convexMeasureDef_756 h).toNNReal : ℝ≥0) : ℝ) = convexMeasureDef_756 h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (convexMeasureDef_756 h).toNNReal
      lo := lo
      PolynomialRingsNs1632 := r
      b := (IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η
      c := (mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η
      a_pos := Real.toNNReal_pos.mpr ha0
      prop_fld_752 := hlo
      prop_fld_1202 := by rw [hac]; exact hp
      prop_fld_1900 := hrn
      val_fld_794 := convex_measure_prop_lem_1270 _ r 1 (abs_le_lem_70 i) (convex_measure_le_lem_1668 i) (fun j k hj => convex_measure_eq_zero_lem_386 hr i hj k)
      val_fld_3512 := convex_measure_prop_lem_1270 _ r (2 * (r : ℝ≥0)) (convex_measure_le_lem_1698 i) (convex_measure_le_lem_4070 i)
        (fun j k hj => convex_measure_eq_zero_lem_224 hr i hj k)
      prop_fld_1162 := convex_measure_le_lem_556 _ 1 (abs_le_lem_70 i)
      prop_fld_168 := convex_measure_lt_of_exp_lem_2 hN h_step_hyp_56588 h_step_hyp_47430 _ (convex_measure_prop_lem_1354 hN i)
      prop_fld_2332 := convex_measure_lt_of_exp_lem_2 hN h_step_hyp_56588 h_step_hyp_47430 _ (convex_measure_prop_lem_178 hN i)
      prop_fld_2168 := fun j μ => by
        unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
        split_ifs
        · exact convex_measure_le_lem_1434 hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [IsAbsLePred30, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold convexMeasureDef_756 at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [convex_measure_exists_lem_524 _ hμ0]
      have h_step_hyp_41738 : μ ∉ IsExpAbsLePred6 h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => h_step_hyp_41738 hc.2]
    · rw [log_eq_lem_182 _ hμ0]
      obtain ⟨t1, t2⟩ := log_exp_le_lem_78 hh hη hμ0
      have hnI : ¬ IsExpLePred8 h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold convexMeasureDef_756 at hI1
        nlinarith [hN.prop_fld_1198]
      have hiff := convex_measure_iff_of_exp_lem (k₀ := k₀) hh hη t1 t2
      unfold IsConvexMeasureLtPred50
      rw [ite_eq_right hnI]
      by_cases hW : IsSumLePred60 η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast convex_measure_le_lem_556 _ (2 * (r : ℝ≥0)) (convex_measure_le_lem_1698 i) j μ

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs870
