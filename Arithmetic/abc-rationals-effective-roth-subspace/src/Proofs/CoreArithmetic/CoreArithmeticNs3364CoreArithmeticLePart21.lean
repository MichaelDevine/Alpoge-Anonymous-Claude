import Proofs.CoreArithmetic.CoreArithmeticNs3364CombinatoricsGraphNs514
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.ConvexMeasureOrderNs4OrderSumLe1474
import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLe
import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2618CoreArithmeticEq

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem core_arithmetic_le_lem_1752 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664,
    CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_3146 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (linear_recurrence_eq_lem_476 : 0 ≤ k) (δ0 : 0 ≤ δ) (matrix_linear_eq_lem_4296 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have core_arithmetic_eq_lem_15176 : v ≤ a + k * e := by nlinarith [mul_nonneg linear_recurrence_eq_lem_476 e0, mul_le_mul_of_nonneg_left hcs linear_recurrence_eq_lem_476]
  have polynomial_rings_eq_lem_5740 : k * e ≤ k := mul_le_of_le_one_right linear_recurrence_eq_lem_476 e1
  have matrix_linear_eq_lem_6442 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_le_hyp_8316 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem core_arithmetic_prop_of_log_prime_lem {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.IsLogLePred24 C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.ConvexMeasureReductionNs2 x) (hxR : ConvexMeasureNs2026.ConvexMeasureNs836 x R) (hT : A.ConvexMeasureNs104 T)
    (hΛ : (A.pl q).convex_measure_eq_lem_7024 Λ = 0) (hp : (A.pl q).convex_measure_eq_lem_7024 p = 0) (matrix_eq_zero_lem_168 : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ))
    (h_mem_hyp_3566 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - δ * J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -CoreArithmeticNs2618.logPrimePrimeDef d q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X) (hY :
        CoreArithmeticNs2618.logPrimePrimeDef d q Λ x ≤ Y) :
    k * CoreArithmeticNs2618.logPrimeDef_4 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + k)) := by
  rw [convex_measure_eq_zero_lem_266] at h_mem_hyp_3566
  set V := x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T
  have hIR : ConvexMeasureNs2026.ConvexMeasureNs836 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) R :=
    ((Heights.ConvexMeasureOrderNs4.convex_measure_iff_lem_88 T).smul k).mono (by simpa using hk)
  have prod_prop_lem := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.abs_eq_zero_lem_246 A d q p hp).2 C x _ R hC hR hx ((MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator
      hT).smul _) hxR hIR
  rw [(CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.abs_eq_zero_lem_246 A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at prod_prop_lem
  have hlip := (abs_le.1 ((CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : CoreArithmeticNs2618.logPrimePrimeDef d q p x = CoreArithmeticNs2618.logPrimePrimeDef d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold CoreArithmeticNs2618.logPrimePrimeDef; ring
  have e1 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
    simpa using CoreArithmeticNs1568.matrix_linear_le_lem_668 (Heights.ConvexMeasureOrderNs4.convex_measure_iff_lem_88 (M := A.M) T)
  have matrix_linear_eq_lem_4296 : norm_integral_eq_of_measurable_lem V.matrix_linear_eq_lem_3254 ^ 2 = norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ^ 2 +
      2 * ((k : ℝ) * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254) := by
    rw [← core_arithmetic_le_lem_1752, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x.matrix_linear_eq_lem_3254,
      NNReal.coe_natCast, mul_pow]
  have hcs : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 :=
    (le_abs_self _).trans (abs_le_lem_606 _ _)
  have key := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3146 (convex_measure_eq_zero_lem_728 _)
    (convex_measure_eq_zero_lem_728 _) e1 (Nat.cast_nonneg k) hδ matrix_linear_eq_lem_4296 hcs) matrix_eq_zero_lem_168
  have h_step_hyp_42908 := mul_le_mul_of_nonneg_left hdist (convex_measure_eq_zero_lem_728 V.matrix_linear_eq_lem_3254)
  linarith

private theorem core_arithmetic_eq_lem_1592 {A : MatrixLinearNs110} (g : SchemesCurvesNs400) (T : A.M.Sub Unit) :
    A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (FilteredRingGrading.propIndicator T) = FilteredRingGrading.propIndicator (CoreArithmeticNs2618.primeDef_246 A g T) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_2926]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs <;> simp [CoreArithmeticNs2618.primeDef_246]

private theorem core_arithmetic_eq_lem_6102 {A : MatrixLinearNs110} (g : SchemesCurvesNs400) (y : A.M.F) :
    A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 = (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 := by
  change A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)) =
    (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem)
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_1200, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]

private theorem core_arithmetic_eq_lem_24770 {A : MatrixLinearNs110} (g : SchemesCurvesNs400) (S : A.M.Sub Unit) :
    CoreArithmeticNs2618.primeDef_246 A g (CoreArithmeticNs2618.primeDef_246 A g⁻¹ S) = S := by
  simp only [CoreArithmeticNs2618.primeDef_246]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem core_arithmetic_prop_of_prime_lem_52 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {J c combinatoricsGraphDef_120 eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : SchemesCurvesNs400} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.ConvexMeasureNs104 S) (hK : A.ConvexMeasureNs104 K)
    (hp : (A.pl q).convex_measure_eq_lem_7024 p = 0) (matrix_eq_zero_lem_168 : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (h_sum_hyp_82 : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → CoreArithmeticNs2618.logPrimeDef_4 d q p T ≤ J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254
        + combinatoricsGraphDef_120)
    (hL : ∀ T, CoreArithmeticNs2618.logPrimeDef_4 d q Λ T + J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - eL ≤
        CoreArithmeticNs2618.logPrimeDef_4 d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    CoreArithmeticNs2618.logPrimeDef_6 A q S K ≤ J * c * ConvexMeasureNs2062.rel S K - CoreArithmeticNs2618.logPrimeDef_4 d q (g • Λ) S -
        CoreArithmeticNs2618.logPrimeDef_4 d q Λ K + 4 + 2 * combinatoricsGraphDef_120 +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have val_fld_6544 := core_arithmetic_eq_lem_24770 g S
  have hS' : A.ConvexMeasureNs104 (CoreArithmeticNs2618.primeDef_246 A g⁻¹ S) := hS.arithmeticAction g⁻¹
  have hsup := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.val_fld_5808 A d q p S K hS hK).2
  have h_eq_hyp_4148 := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.core_arithmetic_eq_lem_2864 A d q g p).2.1 _ hS'
  have h_eq_hyp_1142 := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.core_arithmetic_eq_lem_2864 A d q g Λ).2.1 _ hS'
  rw [val_fld_6544] at h_eq_hyp_4148 h_eq_hyp_1142
  have hgp : (A.pl q).convex_measure_eq_lem_7024 (g • p) = 0 := by rw [(A.witt_subspace_eq_lem_2598 q g p).1]; exact hp
  have t2 := (abs_le.1 ((CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x - val T * x.integrable_integral_eq_of_tendsto_lem := by
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, FilteredRingGrading.convex_measure_eq_lem_3758]
  have coreArithmeticDef_1410 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (CoreArithmeticNs2618.primeDef_246 A g⁻¹ S)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (g • x) - val S
      * x.integrable_integral_eq_of_tendsto_lem := by
    rw [← A.toConvexMeasureNs210.convex_measure_eq_lem_6266 g, core_arithmetic_eq_lem_6102, core_arithmetic_eq_lem_6102, core_arithmetic_eq_lem_1592, val_fld_6544, FilteredRingGrading.convex_measure_eq_lem_3122 hm, FilteredRingGrading.convex_measure_eq_lem_3758,
      A.toConvexMeasureNs210.convex_measure_eq_lem_6816]
    rfl
  have artin_galois_eq_of_mvpoly_poly_lem_238 := FilteredRingGrading.convex_measure_le_lem_2190 (le_sup_right : K ≤ S ⊔ K) hSK
  have card_mem_lem_36 := FilteredRingGrading.convex_measure_le_lem_3450 (inf_le_left : S ⊓ K ≤ S) h_sum_hyp_82
  have n1 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator S) x' x
  have polynomial_rings_not_lem_24 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator (S ⊓ K)) x x'
  have convexMeasureDef_106 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator S) x (g • x)
  have mvpoly_poly_eq_lem_1986 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm S
  have polynomial_rings_eq_lem_4406 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm (S ⊓ K)
  have d1 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mvpoly_poly_eq_lem_1986
  have d2 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg polynomial_rings_eq_lem_4406
  have d3 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mvpoly_poly_eq_lem_1986
  have absDef_164 : val (S ⊔ K) * x.integrable_integral_eq_of_tendsto_lem + val (S ⊓ K) * x.integrable_integral_eq_of_tendsto_lem = val S * x.integrable_integral_eq_of_tendsto_lem + val K * x.integrable_integral_eq_of_tendsto_lem := by
    rw [← add_mul, ← add_mul, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30]
  have hB : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊔ K)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊓ K)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator K).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (CoreArithmeticNs2618.primeDef_246 A g⁻¹ S)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤
      c * ConvexMeasureNs2062.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, coreArithmeticDef_1410, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872 S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB matrix_eq_zero_lem_168, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (CoreArithmeticNs2618.primeDef_246 A g⁻¹ S)]

end ExplicitBounds.CoreArithmeticNs3364
