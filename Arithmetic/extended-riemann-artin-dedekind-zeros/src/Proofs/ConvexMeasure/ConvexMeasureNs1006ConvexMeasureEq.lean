module
public import Proofs.ConvexMeasure.ConvexMeasureNs1006ConvexMeasureLe
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumEq394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1006

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_eq_lem_4536 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n (c • a) (d • b) = (c : ℝ) * d * sumIntegralDef n a b := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem sqrt_zmod_le_lem (c : ℝ≥0) (P : AbelianHeightsNs136) (h η : ℝ) : (c • P).convex_measure_eq_lem_2594 h η = c • P.convex_measure_eq_lem_2594 h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ]

theorem sqrt_le_of_zmod_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.abs_le_of_zmod_lem w hX
  have h2 := J'.abs_le_of_zmod_lem w hX
  have h3 := J.abs_le_lem_896 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_step_hyp_4904 : 0 ≤ E := by
    have := sc.polynomial_rings_lt_lem_40
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    positivity
  have hG : (c : ℝ) ^ 2 * sumIntegralDef sc.n a a + (d : ℝ) ^ 2 * sumIntegralDef sc.n b b -
      2 * (c * d * sumIntegralDef sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * sumIntegralDef sc.n a a = sumIntegralDef sc.n (c • a) (c • a) := by
      rw [convex_measure_eq_lem_4536]; ring
    have e2 : (d : ℝ) ^ 2 * sumIntegralDef sc.n b b = sumIntegralDef sc.n (d • b) (d • b) := by
      rw [convex_measure_eq_lem_4536]; ring
    have matrix_linear_eq_lem_9940 : (c : ℝ) * d * sumIntegralDef sc.n a b = sumIntegralDef sc.n (c • a) (d • b) := by
      rw [convex_measure_eq_lem_4536]
    rw [e1, e2, matrix_linear_eq_lem_9940, hcd]
    ring
  have has_deriv_eq_lem_62 : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + (d : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 - 2 * (c * d * tensorLiouvilleDef_126 (J.Y X) (J'.Y X)) := by
    have hip : tensorLiouvilleDef_126 (c • J.Y X) (d • J'.Y X) = c * d * tensorLiouvilleDef_126 (J.Y X) (J'.Y X) := by
      rw [convex_measure_le_lem_1476]
    rw [← hip]
    unfold tensorLiouvilleDef_126
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_mem_hyp_4052 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_step_hyp_4904, has_deriv_eq_lem_62]
    have linear_recurrence_eq_lem_486 : (c : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (sumIntegralDef sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have linear_recurrence_eq_lem_500 : (d : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (sumIntegralDef sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have linear_recurrence_eq_lem_320 : (c : ℝ) * d * (sumIntegralDef sc.n a b - E) ≤ c * d * tensorLiouvilleDef_126 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 core_arithmetic_exists_lem_828)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 core_arithmetic_exists_lem_828) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem convex_measure_prop_of_log_lem_14 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {Q : ℕ} [NeZero Q],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    h_step_hyp_43606 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∃ val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q ((IsConvexMeasureLePred34 h η β r k₀ x).convex_measure_eq_lem_2594 h η),
        MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
          (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
          ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc Q _ hN hR hlo mvpoly_poly_ideal_exists_lem_42 J
  have val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q ((IsConvexMeasureLePred34 h η β r k₀ x).convex_measure_eq_lem_2594 h η) := fun x =>
    Classical.choice ((hR.abelian_heights_eq_lem_2442 _ (convex_measure_prop_lem_1054 hN x)).1 Q hlo mvpoly_poly_ideal_exists_lem_42)
  refine ⟨val_fld_1388, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (convexMeasureDef_276 β r : ℝ≥0) with h_step_hyp_49854
  set artinGaloisDef_132 : ArtinGaloisNs1314 Φ β r → ℝ≥0 := fun x => ((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : MatrixLinearNs1134 fun o (x : ArtinGaloisNs1314 Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := convex_measure_iff_lem_316.1 hX'
  have h_le_hyp_11368 : (ConvexMeasureNs1988.smul ρ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • core_arithmetic_prop_lem_1546 _ _ = _
    rw [CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
    rfl
  have h_mem_hyp_2592 : (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388).Y X = core_arithmetic_prop_lem_1546 Finset.univ fun x => artinGaloisDef_132 x • (val_fld_1388 x).Y fun o => X o x := rfl
  rw [h_le_hyp_11368, h_mem_hyp_2592]
  have hfx : ∀ (x : ArtinGaloisNs1314 Φ β r) (t : ℝ≥0) (y : w.A.M.F), ConvexMeasureConeNs2 (fun o => X o x) y → y.integrable_integral_eq_of_tendsto_lem = 0 →
      ConvexMeasureConeNs2 (fun o => X o x) (t • y) ∧ (t • y).integrable_integral_eq_of_tendsto_lem = 0 := fun x t y hy hm =>
    ⟨(closed_abs_eq_lem_2 _).1.smul t _ hy, by rw [FilteredRingGrading.integral_le_lem_12, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := sum_eq_lem_394 w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => artinGaloisDef_132 x • (val_fld_1388 x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (artinGaloisDef_132 x) _ ((val_fld_1388 x).fix _ (hu x)) ((val_fld_1388 x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_4904 : 0 ≤ E := by have := sc.polynomial_rings_lt_lem_40; positivity
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ := ρ.2
  have h_step_hyp_50908 : ∀ x, (artinGaloisDef_132 x : ℝ) ≤ ρ := by
    intro x
    have hle : artinGaloisDef_132 x ≤ ρ := by
      rw [hcx, h_step_hyp_49854]
      dsimp only
      unfold convexMeasureDef_276
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have h_step_hyp_49442 : ∀ x, dist (ρ • (J x).Y fun o => X o x) (artinGaloisDef_132 x • (val_fld_1388 x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η = artinGaloisDef_132 x • (IsConvexMeasureLePred34 h η β r k₀ x).convex_measure_eq_lem_2594 h η := by
      rw [← sqrt_zmod_le_lem, ← sqrt_zmod_le_lem, convex_measure_eq_lem_5156 hN x]
    refine (sqrt_le_of_zmod_lem_2 (J x) (val_fld_1388 x) ρ (artinGaloisDef_132 x) hrel (hu x)).trans ?_
    have := h_step_hyp_50908 x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (artinGaloisDef_132 x • (val_fld_1388 x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (ArtinGaloisNs1314 Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (artinGaloisDef_132 x • (val_fld_1388 x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (h_step_hyp_49442 x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_8260 : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he val_fld_2864.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have h_le_hyp_566 : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := h_le_hyp_8260
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have matrix_linear_exists_lem_1318 : 0 < t := Real.rpow_pos_of_pos val_fld_2864 _
  have polynomial_rings_le_lem_24 : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_9176 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt matrix_linear_exists_lem_1318.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.polynomial_rings_exists_lem_300.1
    linarith
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 1 = t⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [ht, ← Real.rpow_neg val_fld_2864.le]
    norm_num
  have h_le_hyp_7282 : 2 * Real.sqrt E ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
    rw [h_sum_hyp_8]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← polynomial_rings_le_lem_24, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by positivity
  have hfin : dist (core_arithmetic_prop_lem_1546 Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (core_arithmetic_prop_lem_1546 Finset.univ fun x => artinGaloisDef_132 x • (val_fld_1388 x).Y fun o => X o x) ^ 2 ≤
      ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = convexMeasureDef_276 β r := by simp [h_step_hyp_49854]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) ^ 2 =
        (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * ((ρ : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt prop_fld_1538, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk prop_fld_1538
  have hr0 : 0 ≤ (convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    have : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by rw [h_sum_hyp_8]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1006
