module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ConvexMeasureNs1810

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem measurable_le_lem_38 (P : AbelianHeightsNs136) (h η : ℝ) (j : ℕ) : Measurable (P.convex_measure_eq_lem_2594 h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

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

private theorem convex_measure_le_lem_3664 (i l j : ℕ) (k : ℤ) : ConvexMeasureNs398.convexMeasureDef_458 h η β r k₀ i l j k ≤ 1 := by
  unfold ConvexMeasureNs398.convexMeasureDef_458
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) * IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k
        + mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) j k
      ≤ ((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_le_lem_70 i j k) zero_le) (convex_measure_le_lem_1698 i j k)
    _ = ((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem convex_measure_le_lem_1196 (i l j : ℕ) (k : ℤ) :
    ConvexMeasureNs398.convexMeasureDef_458 h η β r k₀ i l (j + 1) k ≤ ConvexMeasureNs398.convexMeasureDef_458 h η β r k₀ i l j k := by
  unfold ConvexMeasureNs398.convexMeasureDef_458
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (convex_measure_le_lem_1668 i j k) zero_le) (convex_measure_le_lem_4070 i j k)

private theorem convex_measure_eq_zero_lem_940 (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    ConvexMeasureNs398.convexMeasureDef_458 h η β r k₀ i l j k = 0 := by
  unfold ConvexMeasureNs398.convexMeasureDef_458
  rw [convex_measure_eq_zero_lem_386 hr i hj k, convex_measure_eq_zero_lem_224 hr i hj k, mul_zero, zero_add, zero_div]

theorem convex_measure_prop_lem_1440 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (convexMeasureDef_680 h η β r k₀ i l) := by
  have hr : 0 < r := hN.prop_fld_2116
  exact convex_measure_prop_lem_1270 _ n 1 (convex_measure_le_lem_3664 i l) (convex_measure_le_lem_1196 i l)
    (fun j k hj => convex_measure_eq_zero_lem_940 hr i l (le_trans hrn hj) k)

theorem convex_measure_le_lem_2526 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    convexMeasureDef_680 h η β r k₀ i l m μ ≤ 1 := by
  exact convex_measure_le_lem_556 _ 1 (convex_measure_le_lem_3664 i l) m μ

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ConvexMeasureNs1810
