module
public import Proofs.ConvexMeasure.ConvexMeasureNs534ConvexMeasureNePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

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

private theorem convex_measure_eq_lem_5116 (f : ℕ) : convexMeasureDef_512 Λ nd y s f =
    ((Λ).Q f)⁻¹ • IsArtinGaloisEqZeroPred12 (nd.trans (convexMeasureDef_408 Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).matrix_linear_exists_of_poly_lem f s) := rfl

private theorem convex_measure_eq_of_tendsto_lem_14 {x : CoreArithmeticNs2402 M} (h : Tendsto (convexMeasureDef_512 Λ nd y s) atTop (𝓝 x)) : convexMeasureDef_170 p nd y s = x :=
  tendsto_nhds_unique (tendsto_eq_lem_410 p nd y s) h

theorem convex_measure_eq_lem_668 {R : ℕ} (h : ∀ v, ConvexMeasureNs836 (y v) R) : convexMeasureDef_170 p nd y s = IsArtinGaloisEqZeroPred12 nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [ConvexMeasureNs412.Q]
  have hr : ∀ t, (Λ).matrix_linear_exists_of_poly_lem 0 t = t := fun t => by simp [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem]
  rw [sum_le_lem_1184 nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [sum_exists_of_lin_indep_lem, hQ, hr, inv_one, one_smul, show nd.trans (convexMeasureDef_408 Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem convex_measure_eq_lem_7702 {matrix_linear_eq_zero_lem_434 : Fin k' ↪ OnePoint K} {y' : Fin k' → CoreArithmeticNs2402 M} (e : Fin k ↪ Fin k') (hn : ∀ v, matrix_linear_eq_zero_lem_434 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : convexMeasureDef_170 p matrix_linear_eq_zero_lem_434 y' s = convexMeasureDef_170 p nd y s := by
  refine convex_measure_eq_of_tendsto_lem_14 p matrix_linear_eq_zero_lem_434 y' s ((tendsto_eq_lem_410 p nd y s).congr fun f => ?_)
  rw [convex_measure_eq_lem_5116, convex_measure_eq_lem_5116, artin_galois_eq_lem_9698 (nd.trans (convexMeasureDef_408 Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem cont_sum_le_lem_2 (u : CoreArithmeticNs2402 M) : ∑ v, tensorLiouvilleDef_126 (y v) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_170 p nd y s) u := by
  have hip : ∀ {x : ℕ → CoreArithmeticNs2402 M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => tensorLiouvilleDef_126 (x f) u) atTop (𝓝 (tensorLiouvilleDef_126 x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((CoreArithmeticNs3666.cont_eq_lem_206 (X := CoreArithmeticNs2402 M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (tendsto_eq_lem_188 p (y v)))
    (hip (tendsto_eq_lem_410 p nd y s)) fun f => ?_
  simp only [convex_measure_eq_lem_5116, convexMeasureDef_462, convex_measure_eq_lem_1146, ← Finset.mul_sum]
  gcongr
  exact sum_le_lem_1270 _ _ _ _ u

theorem sum_eq_lem_1976 : (convexMeasureDef_170 p nd y s).integrable_integral_eq_of_tendsto_lem = ∑ v, (y v).integrable_integral_eq_of_tendsto_lem := by
  refine tendsto_nhds_unique ((FilteredRingGrading.cont_eq_lem_164.tendsto _).comp (tendsto_eq_lem_410 p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (FilteredRingGrading.cont_eq_lem_164.tendsto _).comp (tendsto_eq_lem_188 p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, convex_measure_eq_lem_5116, convexMeasureDef_462, FilteredRingGrading.integral_le_lem_12, sum_eq_lem_378, Finset.mul_sum]

theorem convex_measure_le_lem_2796 (s' : OnePoint K) : (convexMeasureDef_170 p nd y s).schemes_curves_eq_lem_2 = (convexMeasureDef_170 p nd y s').schemes_curves_eq_lem_2 :=
  FilteredRingGrading.convex_measure_eq_of_tendsto_lem_10 (tendsto_eq_lem_410 p nd y s) (tendsto_eq_lem_410 p nd y s') fun f a => by
    rw [convex_measure_eq_lem_5116, convex_measure_eq_lem_5116, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (convex_measure_ne_zero_lem_76 _ f)), FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (convex_measure_ne_zero_lem_76 _ f)),
      artin_galois_le_lem_1108]

theorem sum_le_lem_1322 (h : ∀ v, y v ≤ y' v) : convexMeasureDef_170 p nd y s ≤ convexMeasureDef_170 p nd y' s :=
  FilteredRingGrading.closed_abs_eq_zero_lem.mem_of_tendsto ((tendsto_eq_lem_410 p nd y s).prodMk_nhds (tendsto_eq_lem_410 p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, convex_measure_eq_lem_5116]
      exact FilteredRingGrading.convex_measure_le_lem_3526 _ (sum_le_lem_642 _ _ _ _ _ fun v => FilteredRingGrading.convex_measure_le_lem_3526 _ (h v))

omit [Infinite K] in
private theorem convex_measure_le_lem_2182 {x : CoreArithmeticNs2402 M} {R R' : ℕ} (h : ConvexMeasureNs836 x R) (hR : R ≤ R') : convex_measure_eq_lem_3002 R' x = x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem convex_measure_prop_lem_1124 {x : CoreArithmeticNs2402 M} {R R' : ℕ} (h : ConvexMeasureNs836 x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    ConvexMeasureNs836 (x.convex_measure_eq_lem_126 q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem sum_eq_lem_2448 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (q : Fin k → ℤ) :
    convexMeasureDef_170 p nd (fun v => (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f)) s = (convexMeasureDef_170 p nd w s).convex_measure_eq_lem_126 (∑ v, q v / (Λ).Q f) := by
  have hQ := convex_measure_ne_zero_lem_76 Λ f
  have sh : ∀ v, (Λ).Q f • (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f) = ((Λ).Q f • w v).convex_measure_eq_lem_126 (q v) := fun v => by
    rw [FilteredRingGrading.convex_measure_eq_lem_1230 hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, ConvexMeasureNs836 ((Λ).Q f • (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact convex_measure_prop_lem_1124 (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := sum_eq_lem_188 (nd.trans (convexMeasureDef_408 Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).convex_measure_eq_lem_126 (q v / (Λ).Q f)) R _ ((Λ).matrix_linear_exists_of_poly_lem f s) q fun v => by
      rw [convex_measure_le_lem_2182 (h v) le_rfl, convex_measure_le_lem_2182 (hl v) le_rfl, sh]
  rw [sum_le_lem_1184 nd s h, sum_le_lem_1184 nd s (w := fun v => (w v).convex_measure_eq_lem_126 _) hl, sum_exists_of_lin_indep_lem, sum_exists_of_lin_indep_lem, key,
    FilteredRingGrading.convex_measure_eq_lem_1230 (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem tendsto_eq_lem_86 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem sum_eq_lem_1100 (c : Fin k → ℝ) :
    convexMeasureDef_170 p nd (fun v => (y v).convex_measure_eq_lem_126 (c v)) s = (convexMeasureDef_170 p nd y s).convex_measure_eq_lem_126 (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (tendsto_eq_lem_86 (c v)).comp (tendsto_prime_eq_lem_10 p)
  refine tendsto_nhds_unique (tendsto_eq_lem_488 p nd s fun v => FilteredRingGrading.tendsto_eq_lem_450 (tendsto_eq_lem_188 p (y v)) (hc v)) ?_
  refine (FilteredRingGrading.tendsto_eq_lem_450 (tendsto_eq_lem_488 p nd s fun v => tendsto_eq_lem_188 p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (sum_eq_lem_2448 p nd s (convex_measure_eq_lem_5720 _ f y) _).symm

theorem convex_measure_eq_lem_5808 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → CoreArithmeticNs2402 M) : convexMeasureDef_170 p nd y s = y 0 ⊞₂ y 1 :=
  convex_measure_eq_of_tendsto_lem_14 p nd y s <| ((convex_measure_le_of_cont_lem_2.tendsto _).comp
    ((tendsto_eq_lem_188 p (y 0)).prodMk_nhds (tendsto_eq_lem_188 p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, convex_measure_eq_lem_5116, artin_galois_eq_lem_4466, convex_measure_eq_lem_5054, convexMeasureDef_462]

theorem convex_measure_eq_zero_lem_834 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → CoreArithmeticNs2402 M) : convexMeasureDef_170 p nd y s = y 0 :=
  convex_measure_eq_of_tendsto_lem_14 p nd y s <| (tendsto_eq_lem_188 p (y 0)).congr fun f => by rw [convex_measure_eq_lem_5116, artin_galois_eq_zero_lem_872]; rfl

theorem convex_measure_eq_zero_lem_1056 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → CoreArithmeticNs2402 M) : convexMeasureDef_170 p nd y s = 0 :=
  convex_measure_eq_of_tendsto_lem_14 p nd y s <| tendsto_const_nhds.congr fun f => by rw [convex_measure_eq_lem_5116, artin_galois_eq_zero_lem_188, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]

theorem convex_measure_eq_lem_3524 {f R : ℕ} {w : Fin k → CoreArithmeticNs2402 M} (h : CoreArithmeticNs2422 Λ f w R) (e : ℕ) :
    convexMeasureDef_170 p (nd.trans (convexMeasureDef_408 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).matrix_linear_exists_of_poly_lem e s) = (Λ).Q e • convexMeasureDef_170 p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, convex_measure_eq_lem_4864, mul_comm]
  have hnd : (nd.trans (convexMeasureDef_408 Λ e)).trans (convexMeasureDef_408 Λ f) = nd.trans (convexMeasureDef_408 Λ (f + e)) :=
    Function.Embedding.ext fun v => (abs_eq_lem_640 _ f e _).symm
  rw [sum_le_lem_1184 _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, sum_le_lem_1184 nd s h,
    ← convex_measure_eq_lem_3662 nd s h e]
  simp only [sum_exists_of_lin_indep_lem, hQ, hnd, ← abs_eq_lem_640, smul_smul, convex_measure_eq_lem_4864, mul_inv, ← mul_assoc, mul_inv_cancel₀ (convex_measure_ne_zero_lem_76 _ e), one_mul]

theorem convex_measure_eq_lem_7560 (e : ℕ) :
    convexMeasureDef_170 p (nd.trans (convexMeasureDef_408 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).matrix_linear_exists_of_poly_lem e s) = (Λ).Q e • convexMeasureDef_170 p nd y s := by
  have hs : ∀ {x : ℕ → CoreArithmeticNs2402 M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (tendsto_eq_lem_488 p _ _ fun v => hs (tendsto_eq_lem_188 p (y v))) ?_
  exact (hs (tendsto_eq_lem_488 p nd s fun v => tendsto_eq_lem_188 p (y v))).congr fun f =>
    (convex_measure_eq_lem_3524 p nd s (convex_measure_eq_lem_5720 _ f y) e).symm

omit [Infinite K] in
theorem convex_measure_eq_lem_2540 (f : ℕ) : (Λ).matrix_linear_exists_of_poly_lem f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem convex_measure_eq_lem_6838 [DecidableEq K] (γ : GL (Fin 2) K) {matrix_linear_eq_zero_lem_434 : Fin k ↪ OnePoint K} (h : ∀ v, matrix_linear_eq_zero_lem_434 v = γ • nd v) :
    convexMeasureDef_170 p matrix_linear_eq_zero_lem_434 y (γ • s) = convexMeasureDef_170 p nd y s := by
  have hr : ∀ f t, (Λ).matrix_linear_exists_of_poly_lem f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).matrix_linear_exists_of_poly_lem f t := fun f t => by
    rw [convex_measure_eq_lem_2540, OnePoint.map_smul]
  refine convex_measure_eq_of_tendsto_lem_14 p matrix_linear_eq_zero_lem_434 y (γ • s) ((tendsto_eq_lem_410 p nd y s).congr fun f => ?_)
  rw [convex_measure_eq_lem_5116, convex_measure_eq_lem_5116, hr, artin_galois_eq_lem_2592 (nd.trans (convexMeasureDef_408 Λ f)) _ _ _ _ (matrix_linear_eq_zero_lem_434 := matrix_linear_eq_zero_lem_434.trans (convexMeasureDef_408 Λ f)) fun v => by
    change (Λ).matrix_linear_exists_of_poly_lem f (matrix_linear_eq_zero_lem_434 v) = _ • (Λ).matrix_linear_exists_of_poly_lem f (nd v); rw [h, hr]]

theorem convex_measure_prop_lem_982 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    convexMeasureDef_170 p nd (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y v)) s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_170 p nd y s) :=
  convex_measure_eq_of_tendsto_lem_14 p nd _ s <| ((ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).continuous.tendsto _ |>.comp (tendsto_eq_lem_410 p nd y s)).congr
    fun f => by simp only [Function.comp_apply, convex_measure_eq_lem_5116, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, ← artin_galois_prop_lem_2286]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
