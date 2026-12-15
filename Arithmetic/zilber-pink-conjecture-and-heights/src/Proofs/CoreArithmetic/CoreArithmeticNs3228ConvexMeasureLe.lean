module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3228
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_3976 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [Closed2.matrix_mem_lem_262] using Closed2.convex_measure_le_lem_3976 (T := v.T) (ι := Unit)

theorem core_arithmetic_le_lem_4830 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [Closed2.matrix_mem_lem_262] using v.T.matrix_mem_lem_52 Unit

theorem core_arithmetic_le_lem_4694 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] {z : FilteredRingGrading 𝔏} {φ : ℝ} (hz : ConvexMeasureExactNs z φ) : z.ConvexMeasureNs78 φ :=
  ⟨fun _ ha => hz.convex_measure_le_lem_3640 ha, hz.2⟩

theorem core_arithmetic_le_lem_2332 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z : FilteredRingGrading 𝔏} {φ : ℝ} (hz : ConvexMeasureExactNs z φ) :
    (v.val_fld_6074 z).pt.1 ≤ v.T.tensorPower (-φ) v.T.o := by
  refine v.convex_measure_le_lem_688 (core_arithmetic_le_lem_4694 hz) (v.T.tendsto_mem_lem_8 _ (core_arithmetic_le_lem_4830 v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.matrix_eq_lem_1346, Closed2.convex_measure_mem_lem_446]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.IsPolynomialRingsExistsPred102 (z.step β) ≤ v.T.o := by simpa [Closed2.matrix_mem_lem_262] using hp.2.1
    calc v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (z.step β)) ≤ v.T.tensorPower (-β) v.T.o :=
          (Closed2.submodule_abs_le_lem_32 (-β) hp.1 (convex_measure_le_lem_3976 v)).2 ho
      _ ≤ v.T.tensorPower (-φ) v.T.o := Closed2.convex_measure_le_lem_3892 (by linarith) (convex_measure_le_lem_3976 v)

theorem core_arithmetic_le_lem_830 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z : FilteredRingGrading 𝔏} {φ δ : ℝ} (hz : ConvexMeasureExactNs z φ)
    (hδ : 0 < δ) : v.T.tensorPower (φ + δ) v.T.o ≤ (v.val_fld_6074 (z.convex_measure_prop_lem δ 0 hδ)).pt.1 := by
  have h_eq_hyp_2112 := v.prop_fld_572 _ (hz.convex_measure_finite_lem_6 hδ)
  have htop : (z.convex_measure_prop_lem δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.convex_measure_prop_lem hδ).convex_measure_le_lem_3640 le_rfl
  have := h_eq_hyp_2112.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.core_arithmetic_eq_lem_14748, neg_neg] using this

theorem core_arithmetic_le_lem_382 {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem core_arithmetic_le_lem_1168 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z : FilteredRingGrading 𝔏} {φ ε : ℝ} (hz : ConvexMeasureExactNs z φ)
    (hε : 0 < ε) : v.T.tensorPower (φ + ε) v.T.o ≤ (v.val_fld_6074 z).pt.1 := by
  set c : v.T.toConvexMeasureNs1682.L Unit := ⟨v.T.tensorPower (φ + ε) v.T.o, v.T.tendsto_mem_lem_8 _ (core_arithmetic_le_lem_4830 v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → FilteredRingGrading 𝔏 := fun k => z.convex_measure_prop_lem (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => ConvexMeasureNs2062.convexMeasureDef_34 (v.val_fld_6074 (w k)).pt (v.val_fld_6074 z).pt) atTop (𝓝 0) := by
    have h_tendsto_hyp_46 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun k : ℕ => √(ConvexMeasureNs1242.rank (v.T.toConvexMeasureNs1682.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using h_tendsto_hyp_46.const_mul (√(ConvexMeasureNs1242.rank (v.T.toConvexMeasureNs1682.L Unit)))
    refine squeeze_zero (fun k => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun k => ?_) mvpoly_poly_ideal_exists_lem_42
    refine (Chain2.cont_le_lem_22 _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.val_fld_6074 (w k)) (v.val_fld_6074 z) ≤ dist (w k) z := by
          simpa using v.closed_abs_le_lem_6.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(mass_2 𝔏) := FilteredRingGrading.convex_measure_le_lem_3330 (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.convex_measure_eq_lem_1214, Real.sqrt_one, mul_one]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ k : ℕ in atTop, c ≤ (v.val_fld_6074 (w k)).pt := by
    obtain ⟨K, hK⟩ := core_arithmetic_le_lem_382 hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.tensorPower (φ + ε) v.T.o ≤ (v.val_fld_6074 (w k)).pt.1
    exact (Closed2.convex_measure_le_lem_3892 (by linarith [hK k hk]) (convex_measure_le_lem_3976 v)).trans (core_arithmetic_le_lem_830 v hz (hδ k))
  exact ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (a := fun _ => c) (x := c)
    (by simpa [ConvexMeasureNs2062.convex_measure_eq_zero_lem_548] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim matrix_linear_eq_of_mvpoly_poly_lem_12

theorem core_arithmetic_le_lem_5252 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z : FilteredRingGrading 𝔏} {φ : ℝ} (hz : ConvexMeasureExactNs z φ) :
    v.T.tensorPower φ v.T.o ≤ (v.val_fld_6074 z).pt.1 := by
  have hN := (v.val_fld_6074 z).pt.2
  refine Closed2.convex_measure_le_lem_2650 hN fun ε hε => ?_
  have hC : v.T.tensorPower (φ + ε) v.T.o ∈ v.T.C Unit := v.T.submodule_lt_lem_10 _ _ (convex_measure_le_lem_3976 v)
  have h := (Closed2.submodule_abs_le_lem_32 (-ε) hC (v.T.prop_fld_1106 Unit hN)).2 (core_arithmetic_le_lem_1168 v hz hε)
  rwa [← Closed2.core_arithmetic_eq_lem_15122 _ _ (convex_measure_le_lem_3976 v), show -ε + (φ + ε) = φ by ring] at h

theorem core_arithmetic_prop_lem_248 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {y : FilteredRingGrading 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : ConvexMeasureExactNs y.matrix_linear_eq_lem_3254 φ) : v.T.Bounded2 (v.nu_2 y).pt.1 φ :=
  ⟨core_arithmetic_le_lem_5252 v hy, core_arithmetic_le_lem_2332 v hy⟩

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3228
