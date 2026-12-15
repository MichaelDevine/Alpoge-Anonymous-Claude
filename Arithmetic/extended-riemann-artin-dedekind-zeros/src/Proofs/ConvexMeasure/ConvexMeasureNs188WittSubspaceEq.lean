module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNe
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ArtinGalois.ConvexMeasureNs1864ArtinGalois2748
public import Proofs.ConvexMeasure.ConvexMeasureNs1864ConvexMeasure1562
public import Proofs.CoreArithmetic.WittSubspaceNs408WittSubspaceLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart43
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

private theorem witt_subspace_eq_lem_3374 {L : Type} [CoreArithmeticExtendNs4 L] (e : ConvexMeasureLatticeNs L) (a b : FilteredRingGrading L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : FilteredRingGrading L, dist u v ^ 2 = tensorLiouvilleDef_126 u u + tensorLiouvilleDef_126 v v - 2 * tensorLiouvilleDef_126 u v := by
    intro u v
    simp only [tensorLiouvilleDef_126, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, ConvexMeasureLatticeNs.convex_measure_le_lem_1476, ConvexMeasureLatticeNs.convex_measure_le_lem_1476, ConvexMeasureLatticeNs.convex_measure_le_lem_1476]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem convex_measure_ne_zero_lem_154 (matrix_linear_eq_zero_lem_912 : ∀ a, N.up.schemes_curves_eq_lem_2 {a} = 0) (h_le_hyp_1094 : N.up.integrable_integral_eq_of_tendsto_lem = 0) (h_tot_deg_le_hyp_6 : N.deriv_norm_integral_le_lem_2.integrable_integral_eq_of_tendsto_lem = 0)
    {y : M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hfp : ConvexMeasureCellNs4 N p fun _ (_ : Unit) => y) (x : AlgClosureLoc6 p → M.F)
    (hx : ∀ s : (AlgClosureLoc6 p)ˣ, ArtinDedekindLSeries.WittSubspaceNs408.IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • y) (x s)) :
    ∃ ξ : CurveReduction p M, ξ.ConvexMeasureNs310 ∧
      (∀ s : AlgClosureLoc6 p, s ≠ 0 → s ≠ 1 → ξ.convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p)) = x s) ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) N.up ξ = -tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty N.deriv_norm_integral_le_lem_2 ξ = -tensorLiouvilleDef_126 N.up y ∧
      ξ.matrix_linear_le_lem_12 ≤ -tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y := by
  classical
  haveI : CompleteSpace (CurveReduction p M) := FilteredRingGrading.matrix_exists_of_lin_indep_lem
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, h_eq_hyp_3386⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have h_step_hyp_34118 : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.convex_measure_le_lem_8 n).step a = ⊤ := by
    intro n a ha
    rw [FilteredRingGrading.convex_measure_le_lem_2954, if_pos ha.le]
  have h_step_hyp_38110 : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.convex_measure_le_lem_8 n).step a = ⊥ := by
    intro n a ha
    rw [FilteredRingGrading.convex_measure_le_lem_2954, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have h_step_hyp_33294 : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.WittSubspaceNs26 p D (max c 0) (y.convex_measure_le_lem_8 n) :=
    fun n D hD => ConvexMeasureNs1864.convex_measure_prop_lem_1562 (h_eq_hyp_3386 D hD ()) _
  choose ξ hfin h_step_hyp_19164 h_step_hyp_27318 h_step_hyp_49360 matrix_linear_eq_lem_5466 using fun n : ℕ =>
    ConvexMeasureNs1864.artin_galois_exists_lem_90 matrix_linear_eq_zero_lem_912 h_le_hyp_1094 h_tot_deg_le_hyp_6 (h_step_hyp_34118 n) (h_step_hyp_38110 n) (h_step_hyp_33294 n)
  have h_step_hyp_26934 : ∀ (n : ℕ) (s : (AlgClosureLoc6 p)ˣ), (s : AlgClosureLoc6 p) ≠ 1 →
      (ξ n).convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = (x s).convex_measure_le_lem_8 n := by
    intro n s hs
    obtain ⟨K, hK⟩ := h_step_hyp_19164 n
    obtain ⟨c', hc'⟩ := hx s
    refine ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.core_arithmetic_le_lem_3692 p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [ConvexMeasureNs1864.convex_measure_eq_lem_2844] at h1
    have h2 := ConvexMeasureNs1864.convex_measure_prop_lem_1060 (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have h_step_hyp_9414 : ∀ (n : ℕ) (s : (AlgClosureLoc6 p)ˣ), dist ((x s).convex_measure_le_lem_8 n) (x s) ≤ dist y (y.convex_measure_le_lem_8 n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.convex_measure_le_lem_8 n) +
        2 * (|c'| / (p : ℝ) ^ D * √(PlacedTensorLiouville.mass_2 (M.Sub Unit)))) atTop (𝓝 (dist y (y.convex_measure_le_lem_8 n))) := by
      have := (((ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.tendsto_prime_eq_lem_8 p |c'|).mul_const
        (√(PlacedTensorLiouville.mass_2 (M.Sub Unit)))).const_mul 2).const_add (dist y (y.convex_measure_le_lem_8 n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(PlacedTensorLiouville.mass_2 (M.Sub Unit)) :=
      ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.witt_subspace_le_lem_242 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).convex_measure_le_lem_8 n) ((g • y).convex_measure_le_lem_8 n) ≤ dist (x s) (g • y) := by
      simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).convex_measure_le_lem_8 n = g • (y.convex_measure_le_lem_8 n) := (ConvexMeasureNs1864.convex_measure_eq_lem_2844 _ _ _).symm
    have matrix_linear_eq_lem_9940 : dist ((g • y).convex_measure_le_lem_8 n) (g • y) = dist y (y.convex_measure_le_lem_8 n) := by
      rw [e2, witt_subspace_eq_lem_3374, dist_comm]
    have t := dist_triangle4 ((x s).convex_measure_le_lem_8 n) ((g • y).convex_measure_le_lem_8 n) (g • y) (x s)
    have matrix_linear_eq_lem_662 := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.convex_measure_le_lem_8 n) with he
  have he0 : Tendsto e atTop (𝓝 0) := FilteredRingGrading.tendsto_abs_integral_eq_lem_2 y
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) :=
    Infinite.of_injective (fun a : AlgClosureLoc6 p => (a : OnePoint (AlgClosureLoc6 p))) OnePoint.coe_injective
  have h_eq_hyp_4600 : ∀ᶠ s : OnePoint (AlgClosureLoc6 p) in cofinite,
      ∃ u : (AlgClosureLoc6 p)ˣ, (u : AlgClosureLoc6 p) ≠ 1 ∧ s = ((u : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    have hfin : ({((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), OnePoint.infty} :
        Set (OnePoint (AlgClosureLoc6 p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra coeff_ne_zero_of_val_lem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at coeff_ne_zero_of_val_lem
      obtain ⟨h0, h1, -⟩ := coeff_ne_zero_of_val_lem
      have h_deriv_hyp_28 : a ≠ 0 := fun h => h0 (by rw [h])
      have h_eq_hyp_8490 : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a h_deriv_hyp_28, h_eq_hyp_8490, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem b ^ 2 - 2 * tensorLiouvilleDef_126 a b = dist a b ^ 2 := by
      intro a b
      simp only [tensorLiouvilleDef_126]
      ring
    have lim : Tendsto (fun s => norm_integral_eq_of_measurable_lem (ξ n) ^ 2 + norm_integral_eq_of_measurable_lem (ξ m) ^ 2 - 2 * tensorLiouvilleDef_126 ((ξ n).convex_measure_eq_lem_120 s) ((ξ m).convex_measure_eq_lem_120 s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ n) (ξ m)).const_mul 2).const_sub (norm_integral_eq_of_measurable_lem (ξ n) ^ 2 + norm_integral_eq_of_measurable_lem (ξ m) ^ 2)
      convert this using 2
      simp only [tensorLiouvilleDef_126]
      ring
    have hb : ∀ᶠ s in cofinite,
        norm_integral_eq_of_measurable_lem (ξ n) ^ 2 + norm_integral_eq_of_measurable_lem (ξ m) ^ 2 - 2 * tensorLiouvilleDef_126 ((ξ n).convex_measure_eq_lem_120 s) ((ξ m).convex_measure_eq_lem_120 s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [h_eq_hyp_4600] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ n) ((u : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
        ← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ m) ((u : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), h_step_hyp_26934 n u hu, h_step_hyp_26934 m u hu, key]
      have t := dist_triangle ((x u).convex_measure_le_lem_8 n) (x u) ((x u).convex_measure_le_lem_8 m)
      have h1 := h_step_hyp_9414 n u
      have h2 := h_step_hyp_9414 m u
      have h3 := dist_comm (x (u : AlgClosureLoc6 p)) ((x u).convex_measure_le_lem_8 m)
      have h4 : dist ((x u).convex_measure_le_lem_8 n) ((x u).convex_measure_le_lem_8 m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have abs_exists_lem_488 : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have h_step_hyp_43414 : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨MatrixLinearNs996, val_fld_4070⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨MatrixLinearNs996, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [val_fld_4070 m hm, val_fld_4070 n hn]
  obtain ⟨h_mem_hyp_4056, hlim⟩ := cauchySeq_tendsto_of_complete h_step_hyp_43414
  have h_tendsto_hyp_44 : Tendsto (fun n : ℕ => y.convex_measure_le_lem_8 n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using FilteredRingGrading.tendsto_abs_integral_eq_lem_2 y)
  have h_step_hyp_3584 : ∀ s : AlgClosureLoc6 p, s ≠ 0 → s ≠ 1 → h_mem_hyp_4056.convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p))) atTop (𝓝 (h_mem_hyp_4056.convex_measure_eq_lem_120 s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => ConvexMeasureNs1422.core_arithmetic_le_lem_2512 (ξ n) h_mem_hyp_4056 _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p))) atTop (𝓝 (x s)) := by
      have matrix_linear_eq_lem_8308 : ∀ n, (ξ n).convex_measure_eq_lem_120 (s : OnePoint (AlgClosureLoc6 p)) = (x s).convex_measure_le_lem_8 n :=
        fun n => h_step_hyp_26934 n (Units.mk0 s h0) h1
      simp_rw [matrix_linear_eq_lem_8308]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) N.up h_mem_hyp_4056 = -tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y := by
    have h1 := ConvexMeasureNs894.tendsto_eq_lem_384 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) N.up (ξ n)) atTop
        (𝓝 (-tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y)) := by
      simp_rw [h_step_hyp_27318]
      exact (ConvexMeasureNs894.tendsto_eq_lem_540 tendsto_const_nhds h_tendsto_hyp_44).neg
    exact tendsto_nhds_unique h1 h2
  have h_mem_hyp_3966 : ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty N.deriv_norm_integral_le_lem_2 h_mem_hyp_4056 = -tensorLiouvilleDef_126 N.up y := by
    have h1 := ConvexMeasureNs894.tendsto_eq_lem_384 OnePoint.infty (tendsto_const_nhds (x := N.deriv_norm_integral_le_lem_2)) hlim
    have h2 : Tendsto (fun n => ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty N.deriv_norm_integral_le_lem_2 (ξ n)) atTop (𝓝 (-tensorLiouvilleDef_126 N.up y)) := by
      simp_rw [h_step_hyp_49360]
      exact (ConvexMeasureNs894.tendsto_eq_lem_540 tendsto_const_nhds h_tendsto_hyp_44).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -tensorLiouvilleDef_126 N.up (y.convex_measure_le_lem_8 n) - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 (y.convex_measure_le_lem_8 n)) atTop
      (𝓝 (-tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y)) :=
    (ConvexMeasureNs894.tendsto_eq_lem_540 tendsto_const_nhds h_tendsto_hyp_44).neg.sub
      (ConvexMeasureNs894.tendsto_eq_lem_540 tendsto_const_nhds h_tendsto_hyp_44)
  have hB : 0 ≤ -tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (matrix_linear_eq_lem_5466 n)
  have h_exists_hyp_264 : ∀ n, (ξ n).PolynomialRingsNs64 ≤ ENNReal.ofReal (-tensorLiouvilleDef_126 N.up (y.convex_measure_le_lem_8 n) - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 (y.convex_measure_le_lem_8 n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (matrix_linear_eq_lem_5466 n)
  have hle : h_mem_hyp_4056.PolynomialRingsNs64 ≤ ENNReal.ofReal (-tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y) := by
    refine (ConvexMeasureNs1422.convex_measure_le_of_tendsto_lem_26 h_mem_hyp_4056 ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h_exists_hyp_264)
  have h_finite_hyp_94 : h_mem_hyp_4056.ConvexMeasureNs310 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h_le_hyp_11704 : h_mem_hyp_4056.matrix_linear_le_lem_12 ≤ -tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨h_mem_hyp_4056, h_finite_hyp_94, h_step_hyp_3584, hc0, h_mem_hyp_3966, h_le_hyp_11704⟩

end ArtinDedekindLSeries.ConvexMeasureNs188
