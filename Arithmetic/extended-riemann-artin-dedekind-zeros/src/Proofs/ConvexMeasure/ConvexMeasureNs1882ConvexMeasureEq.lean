module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNe
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.CoreArithmetic.WittSubspaceNs408WittSubspaceLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1686CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1864.ConvexMeasureNs1882
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

theorem convex_measure_eq_of_abs_lem_18 {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.tendsto_prime_eq_lem_8 p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem convex_measure_eq_lem_7492 {L : Type*} [CoreArithmeticExtendNs4 L] (e : ConvexMeasureLatticeNs L) (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (e • x) = norm_integral_eq_of_measurable_lem x := by
  have h := ConvexMeasureLatticeNs.convex_measure_le_lem_1476 e x x
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at h
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

theorem prod_iff_lem_2 (matrix_linear_eq_zero_lem_912 : ∀ a, N.up.schemes_curves_eq_lem_2 {a} = 0) (h_le_hyp_1094 : N.up.integrable_integral_eq_of_tendsto_lem = 0) (h_tot_deg_le_hyp_6 : N.deriv_norm_integral_le_lem_2.integrable_integral_eq_of_tendsto_lem = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (h_lt_hyp_366 : 0 < C)
    (h_step_hyp_47996 : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → ∀ D : ℕ,
      PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs ((submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2)).convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
        (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    norm_integral_eq_of_measurable_lem (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2)) = norm_integral_eq_of_measurable_lem (C⁻¹ • y) ∧
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ N.up) (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2)) = tensorLiouvilleDef_126 N.up (C⁻¹ • y) ∧
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ N.deriv_norm_integral_le_lem_2) (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2)) = tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_nat_deg_hyp : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → ∀ D : ℕ,
      dist (h.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.witt_subspace_le_lem_242 (div_nonneg (by norm_num) (h_nat_deg_hyp D).le) (h_step_hyp_47996 s hs D)⟩
  have key : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → ∀ z : M.F, N.WittSubspacePointsNs4 z →
      tensorLiouvilleDef_126 z (h.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) = tensorLiouvilleDef_126 z w := by
    intro s hs z hz
    refine convex_measure_eq_of_abs_lem_18 (p := p) (K := norm_integral_eq_of_measurable_lem z * 3 * m) fun D => ?_
    have h1 := abs_le_lem_896 z (h.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
      (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • w)
    have h2 : tensorLiouvilleDef_126 z (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • w) = tensorLiouvilleDef_126 z w := by
      have := ConvexMeasureLatticeNs.convex_measure_le_lem_1476 (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹) z w
      rwa [CoreArithmeticNs1686.core_arithmetic_eq_lem_5246 hz] at this
    rw [h2] at h1
    calc |tensorLiouvilleDef_126 z (h.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) - tensorLiouvilleDef_126 z w|
        ≤ norm_integral_eq_of_measurable_lem z * dist (h.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
          (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • w) := h1
      _ ≤ norm_integral_eq_of_measurable_lem z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (convex_measure_eq_zero_lem_728 z)
      _ = norm_integral_eq_of_measurable_lem z * 3 * m / (p : ℝ) ^ D := by ring
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem h = norm_integral_eq_of_measurable_lem w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgClosureLoc6 p))
    have core_arithmetic_exists_lem_758 : k ≠ 0 := fun e => hk (by simp [e])
    have schemes_curves_mem_lem_272 : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k core_arithmetic_exists_lem_758 : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) ≠ 1 := by rw [Units.val_mk0]; exact schemes_curves_mem_lem_272
    refine convex_measure_eq_of_abs_lem_18 (p := p) (K := 3 * m) fun D => ?_
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 h (((Units.mk0 k core_arithmetic_exists_lem_758 : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
      ← convex_measure_eq_lem_7492 (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D (Units.mk0 k core_arithmetic_exists_lem_758)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.WittSubspacePointsNs4 z → tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) h = tensorLiouvilleDef_126 z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} :
        Set (OnePoint (AlgClosureLoc6 p))).Finite := Set.toFinite _
    have hT := ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; simp at hs
        have schemes_curves_mem_lem_272 : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k core_arithmetic_exists_lem_758 : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) ≠ 1 := by rw [Units.val_mk0]; exact schemes_curves_mem_lem_272
        have := key (Units.mk0 k core_arithmetic_exists_lem_758) hs1 z hz
        rw [Units.val_mk0] at this
        rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472]
        exact this.symm
  exact ⟨h_step_hyp_16176, hip N.up (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3640 N.matrix_linear_eq_lem_3368), hip N.deriv_norm_integral_le_lem_2 (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1652 N.matrix_linear_eq_lem_3368)⟩

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1864.ConvexMeasureNs1882
