module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem cont_measurable_le_lem (a : ℝ) (e : ℕ) : Measurable (contDef_50 a e) := by
  unfold contDef_50
  exact Continuous.measurable (by fun_prop)

theorem convex_measure_le_lem_660 (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ contDef_50 a e μ := le_max_left _ _

theorem convex_measure_le_lem_722 {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : contDef_50 a e μ ≤ a := by
  unfold contDef_50
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem convex_measure_le_lem_3192 (i : Fin (r + 1)) : ArtinDedekindLSeries.ConvexMeasureNs188.rho r i ≤ r / 2 := by
  unfold ArtinDedekindLSeries.ConvexMeasureNs188.rho
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem measurable_eq_lem_116 (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (IsPrimePrimeLtPred6 a B e) := by
  unfold IsPrimePrimeLtPred6 IsAbsLePred30
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem measurable_prop_lem_10 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (convexMeasureDef_88 a lo B) := by
  unfold convexMeasureDef_88
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => measurable_eq_lem_116 a hB e)).compl
  unfold IsAbsLePred30
  exact measurableSet_Ici

theorem measurable_eq_lem_96 (L : ConvexMeasureStruct52 p n) : IsConvexMeasureEqPred56 n (convexMeasureDef_196 r L.a L.b L.c) :=
  ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076.convex_measure_eq_lem_4230 L

theorem convex_measure_prop_of_measurable_lem_76 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    IsConvexMeasureEqPred56 n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := by
  obtain ⟨abs_eq_lem_1044, ⟨MatrixLinearNs2072, hBc⟩, hca, _⟩ := L.val_fld_3512
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := measurable_eq_lem_116 (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (MatrixLinearNs2072 + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ polynomial_rings_le_of_mvpoly_poly_lem_152
    by_cases hm : m < L.PolynomialRingsNs1632
    · simp only [hm, ↓reduceIte]
      have hc := abs_eq_lem_1044 m
      have hg := cont_measurable_le_lem (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [IsConvexMeasureLtPred14, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have h_step_hyp_23764 : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [IsAbsLePred30, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ MatrixLinearNs2072 := by exact_mod_cast hBc m μ
      have hg0 := convex_measure_le_lem_660 (L.a : ℝ) e μ
      have hg := convex_measure_le_lem_722 ha e h_step_hyp_23764
      have h1 : contDef_50 L.a e μ * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i ≤ contDef_50 L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (convex_measure_le_lem_3192 i) hg0
      have h2 : contDef_50 L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * MatrixLinearNs2072 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [IsConvexMeasureLtPred14, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.PolynomialRingsNs1632) h2
  · funext μ
    have hD : ¬ m < L.PolynomialRingsNs1632 := by
      have := L.prop_fld_1900
      omega
    simp [IsConvexMeasureLtPred14, hD]

theorem convex_measure_prop_of_measurable_lem_52 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : MeasurableSet B) :
    IsConvexMeasureEqPred56 n (convexMeasureDef_502 r L.a L.lo L.b L.c B) := by
  obtain ⟨artin_galois_exists_lem_376, _, hba, hbz⟩ := L.val_fld_794
  obtain ⟨abs_eq_lem_1044, ⟨MatrixLinearNs2072, hBc⟩, hca, hcz⟩ := L.val_fld_3512
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_prod_mem_hyp_4 := measurable_prop_lem_10 (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (MatrixLinearNs2072 + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ h_prod_mem_hyp_4
    have hb := artin_galois_exists_lem_376 m
    have hc := abs_eq_lem_1044 m
    fun_prop
  · simp only [convexMeasureDef_502, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ MatrixLinearNs2072 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.prop_fld_1162 m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * MatrixLinearNs2072 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [convexMeasureDef_502, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have polynomial_rings_eq_lem_496 : L.b m = 0 := hbz m (L.prop_fld_1900.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.prop_fld_1900.trans hm)
    simp [convexMeasureDef_502, polynomial_rings_eq_lem_496, hc0]

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362
