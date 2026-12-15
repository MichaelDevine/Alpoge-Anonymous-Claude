module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureBoxNs4

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section Box

theorem convex_measure_eq_lem_6236 (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, convex_measure_eq_lem_5054, ih]

theorem convex_measure_eq_lem_336 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun α => c • u α := by
  unfold core_arithmetic_prop_lem_1546
  rw [convex_measure_eq_lem_6236, List.map_map]
  rfl

theorem artin_galois_le_lem_1814 {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [convex_measure_eq_lem_7224 (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem sum_le_lem_600 {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ s.card * d := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.length_toList]
  exact artin_galois_le_lem_1814 _ u v hd

end Box

section CoreArithmeticNs920

theorem convex_measure_eq_lem_1736 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n (c • a) b = c * sumIntegralDef n a b := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem integrable_eq_lem_108 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : sumIntegralDef n a b = sumIntegralDef n b a := by
  unfold sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem convex_measure_eq_lem_7202 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n a (c • b) = c * sumIntegralDef n a b := by
  rw [integrable_eq_lem_108, convex_measure_eq_lem_1736, integrable_eq_lem_108]

theorem integrable_eq_of_measurable_lem_16 {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast polynomial_rings_lt_lem_106 m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem convex_measure_eq_of_integrable_lem_24 (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    sumIntegralDef n (a + a') b = sumIntegralDef n a b + sumIntegralDef n a' b := by
  unfold sumIntegralDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end CoreArithmeticNs920

section ConvexMeasureNs280

variable {sc : CoreArithmeticNs3364}

theorem sqrt_le_of_zmod_lem_2 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.ConvexMeasureNs1206 sc q a)
    (J' : w.ConvexMeasureNs1206 sc q (c • a)) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J hX)
  have h2 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J' hX)
  have h3 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_896 w J J' hX)
  rw [convex_measure_eq_lem_1736, convex_measure_eq_lem_7202] at h2
  rw [convex_measure_eq_lem_7202] at h3
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, mul_pow, mul_pow, mul_pow, hs]
  set G := sumIntegralDef sc.n a a
  set n1 := norm_integral_eq_of_measurable_lem (J.Y X) ^ 2
  set polynomial_rings_not_lem_24 := norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2
  set i := tensorLiouvilleDef_126 (J.Y X) (J'.Y X)
  have linear_recurrence_eq_lem_486 : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have linear_recurrence_eq_lem_320 : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, h2.2]

theorem convex_measure_eq_of_integrable_lem_16 (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    sumIntegralDef n a (b + b') = sumIntegralDef n a b + sumIntegralDef n a b' := by
  rw [integrable_eq_lem_108, convex_measure_eq_of_integrable_lem_24 n b b' a hb hb', integrable_eq_lem_108 n b a, integrable_eq_lem_108 n b' a]

theorem convex_measure_le_of_zmod_lem_166 {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc q a) (IsAnalyticDetDerivLePred : w.ConvexMeasureNs1206 sc q b)
    (J : w.ConvexMeasureNs1206 sc q (a + b)) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (CoreArithmeticNs896.Y X ⊞₂ IsAnalyticDetDerivLePred.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrable_eq_of_measurable_lem_16 (a := a) (b := c) CoreArithmeticNs896.convex_measure_eq_lem_2594.1 hc CoreArithmeticNs896.le_one hc1 CoreArithmeticNs896.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrable_eq_of_measurable_lem_16 (a := b) (b := c) IsAnalyticDetDerivLePred.convex_measure_eq_lem_2594.1 hc IsAnalyticDetDerivLePred.le_one hc1 IsAnalyticDetDerivLePred.supp
  have core_arithmetic_eq_lem_15124 : sumIntegralDef sc.n (a + b) (a + b) =
      sumIntegralDef sc.n a a + sumIntegralDef sc.n a b + (sumIntegralDef sc.n b a + sumIntegralDef sc.n b b) := by
    rw [convex_measure_eq_of_integrable_lem_24 _ _ _ _ (ia _ J.convex_measure_eq_lem_2594.1 J.le_one) (ib _ J.convex_measure_eq_lem_2594.1 J.le_one),
      convex_measure_eq_of_integrable_lem_16 _ _ _ _ (ia _ CoreArithmeticNs896.convex_measure_eq_lem_2594.1 CoreArithmeticNs896.le_one) (ib _ CoreArithmeticNs896.convex_measure_eq_lem_2594.1 CoreArithmeticNs896.le_one),
      convex_measure_eq_of_integrable_lem_16 _ _ _ _ (ia _ IsAnalyticDetDerivLePred.convex_measure_eq_lem_2594.1 IsAnalyticDetDerivLePred.le_one) (ib _ IsAnalyticDetDerivLePred.convex_measure_eq_lem_2594.1 IsAnalyticDetDerivLePred.le_one)]
  have h_step_hyp_32284 : sumIntegralDef sc.n (a + b) a = sumIntegralDef sc.n a a + sumIntegralDef sc.n b a :=
    convex_measure_eq_of_integrable_lem_24 _ _ _ _ (ia _ CoreArithmeticNs896.convex_measure_eq_lem_2594.1 CoreArithmeticNs896.le_one) (ib _ CoreArithmeticNs896.convex_measure_eq_lem_2594.1 CoreArithmeticNs896.le_one)
  have h_step_hyp_45612 : sumIntegralDef sc.n (a + b) b = sumIntegralDef sc.n a b + sumIntegralDef sc.n b b :=
    convex_measure_eq_of_integrable_lem_24 _ _ _ _ (ia _ IsAnalyticDetDerivLePred.convex_measure_eq_lem_2594.1 IsAnalyticDetDerivLePred.le_one) (ib _ IsAnalyticDetDerivLePred.convex_measure_eq_lem_2594.1 IsAnalyticDetDerivLePred.le_one)
  have core_arithmetic_eq_lem_14936 := integrable_eq_lem_108 sc.n a b
  have n1 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w CoreArithmeticNs896 hX)
  have polynomial_rings_not_lem_24 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w IsAnalyticDetDerivLePred hX)
  have convexMeasureDef_106 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J hX)
  have core_arithmetic_le_lem_5274 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_896 w CoreArithmeticNs896 IsAnalyticDetDerivLePred hX)
  have h_eq_hyp_5586 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_896 w J CoreArithmeticNs896 hX)
  have h_eq_hyp_8850 := abs_le.1 (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_896 w J IsAnalyticDetDerivLePred hX)
  have prod_prop_lem := convex_measure_le_lem_3684 (J.Y X) (CoreArithmeticNs896.Y X) (IsAnalyticDetDerivLePred.Y X)
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_500 (CoreArithmeticNs896.Y X ⊞₂ IsAnalyticDetDerivLePred.Y X), mul_pow, hs]
  linarith [n1.2, polynomial_rings_not_lem_24.2, convexMeasureDef_106.2, core_arithmetic_le_lem_5274.2, h_eq_hyp_5586.1, h_eq_hyp_8850.1]

theorem convex_measure_le_lem_824 (hT : IsTendstoEqPred20 sc) {n : ℝ} (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ tendstoDef sc 1 * √n := by
  have val_fld_5822 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_8126 : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_14096 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg h_lt_hyp_1728.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have val_fld_5458 : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_5278 : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left val_fld_5458 he.le).trans h_le_hyp_14096
  have h_eq_hyp_322 : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt core_arithmetic_le_lem_1142, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right h_le_hyp_8126 (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left val_fld_5822 (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h_eq_hyp_322
  have h_sum_hyp_8 := ConvexMeasureNs1002.convex_measure_le_lem_2876 hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt core_arithmetic_le_lem_1142
    _ ≤ √n * tendstoDef sc 1 := mul_le_mul_of_nonneg_left (hle.trans h_sum_hyp_8) hsn
    _ = tendstoDef sc 1 * √n := mul_comm _ _

end ConvexMeasureNs280

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureBoxNs4
