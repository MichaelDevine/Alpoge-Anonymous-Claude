module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem combinatorics_graph_eq_lem_3096 {PolynomialRingsNs1632 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 PolynomialRingsNs1632 b) (h_step_hyp_15138 : PolynomialRingsNs1632 ≤ n) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (h_step_hyp_15138.trans hm'), _root_.smul_zero]

theorem convex_measure_le_lem_2144 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ matrixLinearDef_1192 a b j μ := le_max_left _ _

theorem convex_measure_le_lem_488 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : matrixLinearDef_1192 a b j μ ≤ 3 * a * b j μ := by
  unfold matrixLinearDef_1192
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem abs_le_lem_54 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have matrixLinearDef_1242 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_eq_hyp_8490⟩ | ⟨h1, h_eq_hyp_8490⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := matrixLinearDef_1242

theorem convex_measure_le_of_abs_lem_16 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + matrixLinearDef_1192 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + matrixLinearDef_1192 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := abs_le_lem_54 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (matrixLinearDef_1192 a b j' μ - matrixLinearDef_1192 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(matrixLinearDef_1192 a b j' μ - matrixLinearDef_1192 a b j μ) * ρ| := le_abs_self _
      _ = |matrixLinearDef_1192 a b j' μ - matrixLinearDef_1192 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

theorem abs_le_lem_1672 (i : Fin (r + 1)) : |ConvexMeasureNs188.rho r i| ≤ r / 2 := by
  unfold ConvexMeasureNs188.rho
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem mvpoly_poly_deriv_eq_zero_lem_38 (i : Fin r) : ConvexMeasureNs188.rho r i.succ = ConvexMeasureNs188.rho r i.castSucc - 1 := by
  unfold ConvexMeasureNs188.rho
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem convex_measure_eq_lem_4230 (L : ConvexMeasureStruct52 p n) : IsConvexMeasureEqPred56 n (convexMeasureDef_196 r L.a L.b L.c) := by
  obtain ⟨artin_galois_exists_lem_376, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, hba, hbz⟩ := L.val_fld_794
  obtain ⟨abs_eq_lem_1044, ⟨MatrixLinearNs2072, hBc⟩, hca, hcz⟩ := L.val_fld_3512
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (MatrixLinearNs2072 + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := artin_galois_exists_lem_376 m
    have hc := abs_eq_lem_1044 m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold matrixLinearDef_1192
    fun_prop
  · simp only [convexMeasureDef_196, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ MatrixLinearNs2072 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.prop_fld_1162 m μ
      have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := convex_measure_le_lem_2144 (L.a : ℝ) L.b m μ
      have hg := convex_measure_le_lem_488 ha L.b m μ
      have hρ := (abs_le.mp (abs_le_lem_1672 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : matrixLinearDef_1192 L.a L.b m μ * ConvexMeasureNs188.rho r i ≤ matrixLinearDef_1192 L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : matrixLinearDef_1192 L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * MatrixLinearNs2072 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [convexMeasureDef_196, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.prop_fld_2168 m μ
      have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := convex_measure_le_of_abs_lem_16 (r := r) ha L.b (hba m μ) (abs_le_lem_1672 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have polynomial_rings_eq_lem_496 : L.b m μ = 0 := by simp [hbz m (L.prop_fld_1900.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.prop_fld_1900.trans hm)]
    have hg : matrixLinearDef_1192 L.a L.b m μ = 0 := by
      unfold matrixLinearDef_1192
      rw [polynomial_rings_eq_lem_496]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [convexMeasureDef_196, Set.indicator, Pi.zero_apply]
    rw [hg, polynomial_rings_eq_lem_496, hc0]
    simp

theorem convex_measure_le_lem_2988 (L : ConvexMeasureStruct52 p n) : IsConvexMeasureLePred148 p (convexMeasureDef_196 r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [convexMeasureDef_196, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [mvpoly_poly_deriv_eq_zero_lem_38]
      have := convex_measure_le_lem_2144 (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [convexMeasureDef_196, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [mvpoly_poly_deriv_eq_zero_lem_38]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.prop_fld_2168 j μ
      have hb := L.val_fld_794.2.2.1 j μ
      have h := convex_measure_le_of_abs_lem_16 (r := r) ha L.b hb (abs_le_lem_1672 i.castSucc)
      have hg := convex_measure_le_lem_488 ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076
