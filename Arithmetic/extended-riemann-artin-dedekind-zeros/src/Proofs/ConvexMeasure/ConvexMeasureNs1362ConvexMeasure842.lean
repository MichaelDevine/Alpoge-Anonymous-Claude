module
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

def convexMeasureDef_842 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def convexMeasureDef_268 (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem convex_measure_eq_lem_2744 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • coreArithmeticDef_1914 r b c = convexMeasureDef_842 r a b c + convexMeasureDef_268 r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, coreArithmeticDef_1914, convexMeasureDef_842, convexMeasureDef_268]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem convex_measure_eq_lem_3478 (L : ConvexMeasureStruct52 p n) : IsConvexMeasureEqPred56 n (convexMeasureDef_842 r L.a L.b L.c) := by
  intro i
  obtain ⟨artin_galois_exists_lem_376, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, hba, hbz⟩ := L.val_fld_794
  obtain ⟨abs_eq_lem_1044, ⟨MatrixLinearNs2072, hBc⟩, hca, hcz⟩ := L.val_fld_3512
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * matrixDetMatrixDef_18) + L.a * MatrixLinearNs2072, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (artin_galois_exists_lem_376 m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (abs_eq_lem_1044 m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (h_step_hyp_18248 m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have polynomial_rings_eq_lem_496 := hbz m (L.prop_fld_1900.trans hm)
    have hc0 := hcz m (L.prop_fld_1900.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [convexMeasureDef_842, polynomial_rings_eq_lem_496, hc0, hz]

theorem convex_measure_eq_lem_4146 (L : ConvexMeasureStruct52 p n) : IsConvexMeasureEqPred56 n (convexMeasureDef_268 r L.a L.b) := by
  intro i
  obtain ⟨artin_galois_exists_lem_376, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, hba, hbz⟩ := L.val_fld_794
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * matrixDetMatrixDef_18), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (artin_galois_exists_lem_376 m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (h_step_hyp_18248 m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have polynomial_rings_eq_lem_496 := hbz m (L.prop_fld_1900.trans hm)
    funext μ
    simp [convexMeasureDef_268, polynomial_rings_eq_lem_496]

theorem convex_measure_le_lem_3016 (L : ConvexMeasureStruct52 p n) : ConvexMeasureNs1216 p (convexMeasureDef_842 r L.a L.b L.c) := by
  intro i j μ _
  simp only [convexMeasureDef_842]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem convex_measure_le_lem_638 (L : ConvexMeasureStruct52 p n) : ConvexMeasureNs1216 p (convexMeasureDef_268 r L.a L.b) := by
  intro i j μ _
  simp only [convexMeasureDef_268]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem convex_measure_le_lem_1026 (L : ConvexMeasureStruct52 p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    convexMeasureDef_842 r L.a L.b L.c i.castSucc l μ ≤ convexMeasureDef_842 r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [convexMeasureDef_842]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem cont_integrable_measurable_exists_lem : ∀ᵐ μ ∂(zmodDef_38 p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold zmodDef_38
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_eq_of_measurable_lem_14 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ)) (zmodDef_38 p) := by
  obtain ⟨ArtinGaloisNs1484, hBf⟩ := hfB
  obtain ⟨CoreArithmeticNs1276, hBg⟩ := hgB
  have supp_coeff_eq_lem_2 : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := hf.indicator AnalyticZeroFree.Cone.measurable_eq_lem_68
  have coreArithmeticDef_2634 : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) := hg.indicator AnalyticZeroFree.Cone.measurable_eq_lem_68
  refine Integrable.of_bound (supp_coeff_eq_lem_2.coe_nnreal_real.mul coreArithmeticDef_2634.coe_nnreal_real).aestronglyMeasurable
    ((ArtinGaloisNs1484 : ℝ) * CoreArithmeticNs1276) ?_
  filter_upwards [cont_integrable_measurable_exists_lem (p := p)] with μ hμ
  have h1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ ArtinGaloisNs1484 := by
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ ≤ CoreArithmeticNs1276 := by
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_eq_zero_lem_272 (r : ℕ) : ∑ i : Fin (r + 1), ArtinDedekindLSeries.ConvexMeasureNs188.rho r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ArtinDedekindLSeries.ConvexMeasureNs188.rho, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem convex_measure_le_lem_320 (i : Fin (r + 1)) : ArtinDedekindLSeries.ConvexMeasureNs188.rho r (Fin.rev i) = -ArtinDedekindLSeries.ConvexMeasureNs188.rho r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [ArtinDedekindLSeries.ConvexMeasureNs188.rho, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem convex_measure_eq_lem_7450 (L : ConvexMeasureStruct52 p n) :
    3 * (primeSumPrimeDef p n (convexMeasureDef_842 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) +
      primePrimeDef_12 p n (convexMeasureDef_268 r L.a L.b) (convexMeasureDef_196 r L.a L.b L.c)) - sumPrimeDef_10 p n (convexMeasureDef_196 r L.a L.b L.c) =
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) := by
  have h_tendsto_hyp_104 : IsConvexMeasureEqPred56 n (convexMeasureDef_842 r L.a L.b L.c) := convex_measure_eq_lem_3478 L
  have h_step_hyp_11428 : IsConvexMeasureEqPred56 n (convexMeasureDef_268 r L.a L.b) := convex_measure_eq_lem_4146 L
  have h_step_hyp_13734 : IsConvexMeasureEqPred56 n (convexMeasureDef_196 r L.a L.b L.c) := ConvexMeasureNs1076.convex_measure_eq_lem_4230 L
  set Y := convexMeasureDef_842 r L.a L.b L.c with hY
  set X := convexMeasureDef_268 r L.a L.b with hX
  set K := convexMeasureDef_196 r L.a L.b L.c with hK
  have core_arithmetic_lt_lem_330 : ∀ {T : AbsAbsStruct r}, IsConvexMeasureEqPred56 n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have h_step_hyp_16002 : ∀ {T : AbsAbsStruct r}, IsConvexMeasureEqPred56 n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have matrix_linear_mem_lem_2754 : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_step_hyp_51692 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have IsCoreArithmeticLePred400 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Y i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_14 (h_step_hyp_16002 h_tendsto_hyp_104 i j) (h_step_hyp_16002 h_step_hyp_13734 i j) (core_arithmetic_lt_lem_330 h_tendsto_hyp_104 i j) (core_arithmetic_lt_lem_330 h_step_hyp_13734 i j)
  have polynomialRingsDef_1182 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (X i j) μ : ℝ) *
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K (Fin.rev i) j) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_14 (h_step_hyp_16002 h_step_hyp_11428 i j) (h_step_hyp_16002 h_step_hyp_13734 _ j) (core_arithmetic_lt_lem_330 h_step_hyp_11428 i j) (core_arithmetic_lt_lem_330 h_step_hyp_13734 _ j)
  have coreArithmeticDef_2008 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) *
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_14 (h_step_hyp_16002 h_step_hyp_13734 i j) matrix_linear_mem_lem_2754 (core_arithmetic_lt_lem_330 h_step_hyp_13734 i j) h_step_hyp_51692
  have h_step_hyp_18516 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_14 (h_step_hyp_16002 h_step_hyp_13734 i j) (h_step_hyp_16002 h_step_hyp_13734 i j) (core_arithmetic_lt_lem_330 h_step_hyp_13734 i j) (core_arithmetic_lt_lem_330 h_step_hyp_13734 i j)
  have matrix_linear_exists_lem_288 : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Y i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ)) +
      3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (X i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ matrix_linear_eq_lem_80 p
    swap
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hm]
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ IsAbsLePred30 (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, convexMeasureDef_196]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have h_step_hyp_23764 : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have val_fld_5594 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, h_finrank_le_hyp_74⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = matrixLinearDef_1192 (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, h_finrank_le_hyp_74]; rfl
    have h_step_hyp_62116 : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [h_finrank_le_hyp_74, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have h_step_hyp_3412 : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [h_finrank_le_hyp_74]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ ArtinDedekindLSeries.ConvexMeasureNs188.rho r i ∧ ArtinDedekindLSeries.ConvexMeasureNs188.rho r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [ArtinDedekindLSeries.ConvexMeasureNs188.rho]
      constructor <;> linarith
    have h_step_hyp_18030 : ∀ i, (K i j μ : ℝ) = A + g * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i := fun i => by
      have e : K i j μ = (A + g * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, convexMeasureDef_196]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_hyp_3412) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ ArtinDedekindLSeries.ConvexMeasureNs188.rho r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le val_fld_5594]
    have h_step_hyp_5208 : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + ArtinDedekindLSeries.ConvexMeasureNs188.rho r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, convexMeasureDef_842, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← h_finrank_le_hyp_74, ArtinDedekindLSeries.ConvexMeasureNs188.rho]
        ring
    have h_step_hyp_14060 : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + ArtinDedekindLSeries.ConvexMeasureNs188.rho r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, convexMeasureDef_268, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, ArtinDedekindLSeries.ConvexMeasureNs188.rho]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i) (fun i _ => by
        rw [h_step_hyp_5208 i, h_step_hyp_14060 i, h_step_hyp_18030 i, h_step_hyp_18030 (Fin.rev i), convex_measure_le_lem_320, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i ^ 2) * h_step_hyp_62116 +
          ArtinDedekindLSeries.ConvexMeasureNs188.rho r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, sum_eq_zero_lem_272, mul_zero]
  have hL : 3 * (primeSumPrimeDef p n Y K + primePrimeDef_12 p n X K) - sumPrimeDef_10 p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Y i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ)) +
      3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (X i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂zmodDef_38 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Y i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ)) +
        3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (X i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂zmodDef_38 p =
        ∑ i : Fin (r + 1), (3 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Y i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j)) +
          3 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (X i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K (Fin.rev i) j)) -
          2 * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (Y i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ)) +
          3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (X i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K (Fin.rev i) j) μ : ℝ))) (zmodDef_38 p) :=
        fun i => ((IsCoreArithmeticLePred400 i j).const_mul 3).add ((polynomialRingsDef_1182 i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((coreArithmeticDef_2008 i j).const_mul (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i)).const_mul 2),
          integral_add ((IsCoreArithmeticLePred400 i j).const_mul 3) ((polynomialRingsDef_1182 i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((coreArithmeticDef_2008 i j).const_mul (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold primePrimeDef_12 primeSumPrimeDef sumPrimeDef_10 AnalyticZeroFree.Cone.matrixMatrixDef_4
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : primeSumPrimeDef p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) ∂zmodDef_38 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) ∂zmodDef_38 p =
        ∑ i : Fin (r + 1), primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_step_hyp_18516 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => matrix_linear_exists_lem_288 j μ)
private theorem convex_measure_eq_lem_7268 {Γ : Type} (Y : towerBound → Γ) : ConvexMeasureConeNs2 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

theorem convex_measure_le_of_card_zmod_lem_6 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Δ : Type} {Z' : towerBound → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (h_eq_hyp_5036 : Indep Z Z') (s : Node2) :
    norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) ^ 2 ≤
      tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ y Z s) (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) := by
  classical
  have h_tendsto_hyp_104 : IsConvexMeasureEqPred56 n (convexMeasureDef_842 r L.a L.b L.c) := convex_measure_eq_lem_3478 L
  have h_step_hyp_11428 : IsConvexMeasureEqPred56 n (convexMeasureDef_268 r L.a L.b) := convex_measure_eq_lem_4146 L
  have h_step_hyp_13734 : IsConvexMeasureEqPred56 n (convexMeasureDef_196 r L.a L.b L.c) := ConvexMeasureNs1076.convex_measure_eq_lem_4230 L
  have h_eq_hyp_2782 : IsConvexMeasureLePred148 p (convexMeasureDef_196 r L.a L.b L.c) := ConvexMeasureNs1076.convex_measure_le_lem_2988 L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, ConvexMeasureNs956 (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with core_arithmetic_eq_lem_15176
    · exact (hy v core_arithmetic_eq_lem_15176).convex_measure_eq_lem_7594 h_eq_hyp_5036.2.1
    · exact ⟨∅, convex_measure_eq_lem_7268 _⟩
  have key := ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_prop_of_zmod_lem_280 S hW hn IsConvexMeasureExistsPred82 h_step_hyp_13734 h_eq_hyp_2782 N (fun _ => convexMeasureDef_842 r L.a L.b L.c)
    (fun _ => convexMeasureDef_268 r L.a L.b) (fun _ => h_tendsto_hyp_104) (fun _ => h_step_hyp_11428) (fun _ => convex_measure_le_lem_638 L)
    (fun _ i l μ _ _ => convex_measure_le_lem_1026 L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => convex_measure_le_lem_3016 L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have val_fld_5684 : zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (convexMeasureDef_842 r L.a L.b L.c) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (convexMeasureDef_268 r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.IsSubmoduleIffPred p) = zmodDef_202 S L r N ℓ y Z s := by
    unfold zmodDef_202
    apply ConvexMeasureFrameNs.convex_measure_eq_lem_7684
    intro v core_arithmetic_eq_lem_15176
    rw [convex_measure_eq_lem_2744, convex_measure_eq_lem_5826 S h_tendsto_hyp_104 h_step_hyp_11428 IsConvexMeasureExistsPred82]
    simp only [hud, if_pos core_arithmetic_eq_lem_15176]
  have hn2 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_196 r L.a L.b L.c) Z s) ^ 2 = primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) := by
    rw [← ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_eq_lem_1360 S h_step_hyp_13734 h_step_hyp_13734 IsConvexMeasureExistsPred82 s]
    unfold tensorLiouvilleDef_126
    rw [dist_self]
    ring
  rw [hn2, ← convex_measure_eq_lem_7450 L, ← val_fld_5684]
  exact key

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362
