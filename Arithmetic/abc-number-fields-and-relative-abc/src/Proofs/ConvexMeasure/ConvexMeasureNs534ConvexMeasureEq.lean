module

public import Proofs.ConvexMeasure.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => ConvexMeasureNs412.convexMeasureDef_12 K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → CoreArithmeticNs2402 M) (s : OnePoint K)

theorem convex_measure_eq_lem_668 {R : ℕ} (h : ∀ v, ConvexMeasureNs836 (y v) R) : convexMeasureDef_170 p nd y s = IsArtinGaloisEqZeroPred12 nd y R s := by
  have CoreArithmeticNs3418 : (Λ).Q 0 = 1 := by rw [tendsto_eq_lem_176, pow_zero]
  rw [sum_le_lem_1184 (p := p) (f := 0) (R := R) nd s (by simpa [CoreArithmeticNs2422, CoreArithmeticNs3418] using h), sum_exists_of_lin_indep_lem, CoreArithmeticNs3418, inv_one, one_smul,
    ConvexMeasureNs412.matrix_linear_lt_lem_8]
  exact artin_galois_eq_lem_9698 _ _ _ _ (.refl _) (fun v => ConvexMeasureNs412.matrix_linear_lt_lem_8 _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem convex_measure_eq_lem_7702 {matrix_linear_eq_zero_lem_434 : Fin k' ↪ OnePoint K} {y' : Fin k' → CoreArithmeticNs2402 M} (e : Fin k ↪ Fin k') (hn : ∀ v, matrix_linear_eq_zero_lem_434 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : convexMeasureDef_170 p matrix_linear_eq_zero_lem_434 y' s = convexMeasureDef_170 p nd y s := by
  have level : convexMeasureDef_512 Λ matrix_linear_eq_zero_lem_434 y' s = convexMeasureDef_512 Λ nd y s := funext fun f => congrArg _ <|
    artin_galois_eq_lem_9698 _ _ _ _ e (fun v => congrArg ((Λ).matrix_linear_exists_of_poly_lem f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  rw [convexMeasureDef_170, level, convexMeasureDef_170]

theorem cont_sum_le_lem_2 (u : CoreArithmeticNs2402 M) : ∑ v, tensorLiouvilleDef_126 (y v) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_170 p nd y s) u := by
  have cont : Continuous fun x : CoreArithmeticNs2402 M => tensorLiouvilleDef_126 x u := cont_eq_lem_206.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendsto_eq_lem_188 p (y v)))
    ((cont.tendsto _).comp (tendsto_eq_lem_410 p nd y s)) fun f => ?_
  simp only [Function.comp_apply, convexMeasureDef_462, convexMeasureDef_512, sum_exists_of_lin_indep_lem, convex_measure_eq_lem_1146, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_lem_1270 ..) (by positivity)

theorem sum_eq_lem_1976 : (convexMeasureDef_170 p nd y s).integrable_integral_eq_of_tendsto_lem = ∑ v, (y v).integrable_integral_eq_of_tendsto_lem := by
  refine tendsto_nhds_unique ((FilteredRingGrading.cont_eq_lem_164.tendsto _).comp (tendsto_eq_lem_410 p nd y s))
    ((tendsto_finsetSum _ fun v _ => (FilteredRingGrading.cont_eq_lem_164.tendsto _).comp (tendsto_eq_lem_188 p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, convexMeasureDef_462, convexMeasureDef_512, sum_exists_of_lin_indep_lem, FilteredRingGrading.integral_le_lem_12, sum_eq_lem_378, Finset.mul_sum]

theorem convex_measure_le_lem_2796 (s' : OnePoint K) : (convexMeasureDef_170 p nd y s).schemes_curves_eq_lem_2 = (convexMeasureDef_170 p nd y s').schemes_curves_eq_lem_2 :=
  FilteredRingGrading.convex_measure_eq_of_tendsto_lem_10 (tendsto_eq_lem_410 p nd y s) (tendsto_eq_lem_410 p nd y s') fun f a => by
    simp only [convexMeasureDef_512, sum_exists_of_lin_indep_lem, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (convex_measure_ne_zero_lem_76 Λ f))]
    exact artin_galois_le_lem_1108 ..

theorem sum_le_lem_1322 (h : ∀ v, y v ≤ y' v) : convexMeasureDef_170 p nd y s ≤ convexMeasureDef_170 p nd y' s :=
  FilteredRingGrading.closed_abs_eq_zero_lem.mem_of_tendsto ((tendsto_eq_lem_410 p nd y s).prodMk_nhds (tendsto_eq_lem_410 p nd y' s))
    (.of_forall fun _ => FilteredRingGrading.convex_measure_le_lem_3526 _ (sum_le_lem_642 _ _ _ _ _ fun v => FilteredRingGrading.convex_measure_le_lem_3526 _ (h v)))

theorem sum_eq_lem_2448 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (q : Fin k → ℤ) :
    convexMeasureDef_170 p nd (fun v => (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f)) s = (convexMeasureDef_170 p nd w s).convex_measure_eq_lem_126 (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (convex_measure_ne_zero_lem_76 Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f) = ((Λ).Q f • w v).convex_measure_eq_lem_126 (q v) := fun v => by
    rw [FilteredRingGrading.convex_measure_eq_lem_1230 (convex_measure_ne_zero_lem_76 Λ f), mul_div_cancel₀ _ ne]
  have measurableDef_6 : CoreArithmeticNs2422 Λ f (fun v => (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).convex_measure_eq_lem_126 (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [sum_le_lem_1184 nd s measurableDef_6, sum_le_lem_1184 nd s h, sum_exists_of_lin_indep_lem, sum_exists_of_lin_indep_lem, sum_eq_lem_188 _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(measurableDef_6 v).convex_measure_eq_lem_3002, (h v).convex_measure_eq_lem_3002, scale], FilteredRingGrading.convex_measure_eq_lem_1230 (inv_ne_zero (convex_measure_ne_zero_lem_76 Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendsto_eq_lem_86 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem sum_eq_lem_1100 (c : Fin k → ℝ) :
    convexMeasureDef_170 p nd (fun v => (y v).convex_measure_eq_lem_126 (c v)) s = (convexMeasureDef_170 p nd y s).convex_measure_eq_lem_126 (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendsto_eq_lem_86 (c v)).comp (tendsto_prime_eq_lem_10 p)
  refine tendsto_nhds_unique
    (tendsto_eq_lem_488 p nd s fun v => FilteredRingGrading.tendsto_eq_lem_450 (tendsto_eq_lem_188 p (y v)) (lim v))
    ((FilteredRingGrading.tendsto_eq_lem_450 (tendsto_eq_lem_488 p nd s fun v => tendsto_eq_lem_188 p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (sum_eq_lem_2448 p nd s (convex_measure_eq_lem_5720 Λ f y) _).symm

theorem convex_measure_eq_lem_5808 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → CoreArithmeticNs2402 M) : convexMeasureDef_170 p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendsto_eq_lem_410 p nd y s) (((convex_measure_le_of_cont_lem_2.tendsto (y 0, y 1)).comp
    ((tendsto_eq_lem_188 p (y 0)).prodMk_nhds (tendsto_eq_lem_188 p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, convexMeasureDef_462, convexMeasureDef_512, sum_exists_of_lin_indep_lem, artin_galois_eq_lem_4466, convex_measure_eq_lem_5054]

theorem convex_measure_eq_zero_lem_834 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → CoreArithmeticNs2402 M) : convexMeasureDef_170 p nd y s = y 0 :=
  tendsto_nhds_unique (tendsto_eq_lem_410 p nd y s) ((tendsto_eq_lem_188 p (y 0)).congr fun f => by
    simp only [convexMeasureDef_462, convexMeasureDef_512, sum_exists_of_lin_indep_lem, artin_galois_eq_zero_lem_872])

theorem convex_measure_eq_zero_lem_1056 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → CoreArithmeticNs2402 M) : convexMeasureDef_170 p nd y s = 0 := by
  rw [convex_measure_eq_lem_668 p nd y s (R := 0) (fun v => v.elim0), artin_galois_eq_zero_lem_188]

theorem convex_measure_eq_lem_3524 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (e : ℕ) :
    convexMeasureDef_170 p (nd.trans (convexMeasureDef_408 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).matrix_linear_exists_of_poly_lem e s) = (Λ).Q e • convexMeasureDef_170 p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, convex_measure_eq_lem_4864]
  have measurableDef_6 : CoreArithmeticNs2422 Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [sum_le_lem_1184 _ _ measurableDef_6, sum_le_lem_1184 nd s h, ← convex_measure_eq_lem_3662 nd s h e, sum_exists_of_lin_indep_lem, sum_exists_of_lin_indep_lem, convex_measure_eq_lem_4864, mul_inv, mul_smul, convex_measure_eq_lem_6910,
    ← abs_eq_lem_640]
  exact congrArg _ (artin_galois_eq_lem_9698 _ _ _ _ (.refl _) (fun v => (abs_eq_lem_640 Λ f e _).symm)
    (fun v => (scale v).trans (by rw [convex_measure_eq_lem_4864])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem convex_measure_eq_lem_7560 (e : ℕ) :
    convexMeasureDef_170 p (nd.trans (convexMeasureDef_408 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).matrix_linear_exists_of_poly_lem e s) = (Λ).Q e • convexMeasureDef_170 p nd y s := by
  have cont : Continuous fun x : CoreArithmeticNs2402 M => (Λ).Q e • x :=
    CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendsto_eq_lem_488 p _ _ fun v => (cont.tendsto _).comp (tendsto_eq_lem_188 p (y v)))
    (((cont.tendsto _).comp (tendsto_eq_lem_488 p nd s fun v => tendsto_eq_lem_188 p (y v))).congr fun f =>
      (convex_measure_eq_lem_3524 p nd s (convex_measure_eq_lem_5720 Λ f y) e).symm)

omit [Infinite K] in
theorem convex_measure_eq_lem_2540 (f : ℕ) : (Λ).matrix_linear_exists_of_poly_lem f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, RingHom.coe_pow]
  rfl

theorem convex_measure_eq_lem_6838 [DecidableEq K] (γ : GL (Fin 2) K) {matrix_linear_eq_zero_lem_434 : Fin k ↪ OnePoint K} (h : ∀ v, matrix_linear_eq_zero_lem_434 v = γ • nd v) :
    convexMeasureDef_170 p matrix_linear_eq_zero_lem_434 y (γ • s) = convexMeasureDef_170 p nd y s := by
  have level : convexMeasureDef_512 Λ matrix_linear_eq_zero_lem_434 y (γ • s) = convexMeasureDef_512 Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).matrix_linear_exists_of_poly_lem f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).matrix_linear_exists_of_poly_lem f t := fun t => by
      rw [convex_measure_eq_lem_2540, OnePoint.map_smul]
    rw [convexMeasureDef_512, convexMeasureDef_512, sum_exists_of_lin_indep_lem, sum_exists_of_lin_indep_lem, root, artin_galois_eq_lem_2592 (nd.trans (convexMeasureDef_408 Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).matrix_linear_exists_of_poly_lem f) (h v)).trans (root _)]
  rw [convexMeasureDef_170, level, convexMeasureDef_170]

theorem convex_measure_prop_lem_982 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    convexMeasureDef_170 p nd (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y v)) s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_170 p nd y s) := by
  refine tendsto_nhds_unique (tendsto_eq_lem_410 p nd _ s)
    ((((ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).continuous.tendsto _).comp (tendsto_eq_lem_410 p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, convexMeasureDef_512, sum_exists_of_lin_indep_lem, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, ← artin_galois_prop_lem_2286]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
