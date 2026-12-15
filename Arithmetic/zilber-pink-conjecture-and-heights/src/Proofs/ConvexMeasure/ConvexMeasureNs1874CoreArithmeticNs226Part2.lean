module

public import Proofs.ConvexMeasure.ConvexMeasureNs1874ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε)
variable {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (c : ConvexMeasureNs552 (a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) a') (b' : N.F)

def CoreArithmeticNs226 (v : ArtinGaloisStruct14 p) : N.F := c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem convex_measure_eq_lem_4346 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') (g : MatrixLinearNs2728 p) {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    a'.convexMeasureDef_370 g (CoreArithmeticNs226 Φ c b' v) = CoreArithmeticNs226 Φ c b' (g.1 v) := by
  unfold CoreArithmeticNs226
  rw [convex_measure_eq_lem_1886, hb', ← Φ.prop_fld_2368 g v core_arithmetic_eq_lem_15176]
  exact congrArg (· ⊞₂ b') (c.convex_measure_eq_lem_6662 g _).symm
theorem convex_measure_eq_of_zmod_lem_42 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) (CoreArithmeticNs226 Φ c b' (absZmodDef_34 t)) =
      tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := convex_measure_eq_of_zmod_lem_512 h
  rw [← h₀, ← h₁, ← convex_measure_eq_lem_4346 Φ hb' g (matrix_linear_ne_zero_lem 0), ← convex_measure_eq_lem_4346 Φ hb' g (matrix_linear_ne_zero_lem 1), convex_measure_eq_lem_7042]
variable (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b b')
include hc
theorem convex_measure_eq_lem_7700 (v : ArtinGaloisStruct14 p) : CoreArithmeticNs226 Φ c b' v ⊞₂ c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b = c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H v) :=
  hc.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_4070 (hc.polynomial_rings_prop_lem_2038 _).symm
theorem convex_measure_eq_lem_3040 (v : ArtinGaloisStruct14 p) : FilteredRingGrading.WittSubspacePointsNs4 (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b) b' (CoreArithmeticNs226 Φ c b' v) :=
  hc.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hc.polynomial_rings_prop_lem_2038 _) hc.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652
theorem convex_measure_eq_lem_5322 (z : M.F) (v : ArtinGaloisStruct14 p) :
    tensorLiouvilleDef_126 (c.toConvexMeasureNs2184.convexMeasureDef_370 z) (CoreArithmeticNs226 Φ c b' v) =
      tensorLiouvilleDef_126 (c.toConvexMeasureNs2184.convexMeasureDef_370 z) (c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H v)) - tensorLiouvilleDef_126 z Φ.b := by
  rw [CoreArithmeticNs226, hc.matrix_linear_eq_lem_3368.symm.convex_measure_le_lem_3684 (hc.polynomial_rings_prop_lem_2038 _).symm (hc.polynomial_rings_prop_lem_2038 z).symm]
  linarith [(hc.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (hc.polynomial_rings_prop_lem_2038 z), hc.integral_eq_lem_164 z]
theorem convex_measure_ne_zero_lem_58 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' v) (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b) = 0 := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5322 Φ hc, convex_measure_eq_lem_500 (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b), hc.integral_eq_lem_164, convex_measure_eq_zero_lem_1040 Φ core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_266, sub_self]
theorem convex_measure_eq_lem_3880 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' v) ^ 2 = norm_integral_eq_of_measurable_lem Φ.H₀ ^ 2 - norm_integral_eq_of_measurable_lem Φ.b ^ 2 := by
  rw [CoreArithmeticNs226, convex_measure_le_lem_3988, convex_measure_eq_lem_2442, convex_measure_eq_lem_7316 Φ core_arithmetic_eq_lem_15176, (convex_measure_eq_lem_916 hc.matrix_linear_eq_lem_3368).1, convex_measure_eq_lem_2442]
  linarith [(hc.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (hc.polynomial_rings_prop_lem_2038 (Φ.H v)), hc.integral_eq_lem_164 (Φ.H v), convex_measure_eq_zero_lem_1040 Φ core_arithmetic_eq_lem_15176]
theorem convex_measure_eq_zero_lem_880 : (CoreArithmeticNs226 Φ c b' (e p 0)).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [CoreArithmeticNs226, FilteredRingGrading.convex_measure_eq_lem_1062, hc.matrix_linear_eq_lem_3368.integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_2596, convex_measure_eq_lem_2596, convex_measure_eq_lem_4254]
  exact add_neg_cancel _
theorem convex_measure_le_lem_1874 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.convexMeasureDef_370 (primeDef_232 p 0 n) ξ = ξ) : tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, val_prod_le_lem_4⟩ := Φ.convex_measure_eq_lem_6174.convex_measure_eq_lem_5632 ⟨(k + ·), add_right_injective k⟩
  refine convex_measure_le_lem_2738 (ξ := ξ) (x := fun i => CoreArithmeticNs226 Φ c b' (e p (k + i)))
    (fun n => (hx.convex_measure_le_lem_2370 (val_prod_le_lem_4 ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← convex_measure_eq_lem_7042 a' (primeDef_232 p 0 (k + i)), convex_measure_eq_lem_4346 Φ hb' _ (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_7374,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem convex_measure_le_lem_3096 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') :
    tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) ≤ 0 :=
  convex_measure_le_lem_1874 Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [convex_measure_eq_lem_4346 Φ hb' _ (matrix_linear_ne_zero_lem 1), convex_measure_eq_lem_7374, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem convex_measure_eq_lem_1446 {x x' : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs x x') (hb : FilteredRingGrading.WittSubspacePointsNs4 x x' Φ.b) {v : ArtinGaloisStruct14 p}
    (hH : FilteredRingGrading.WittSubspacePointsNs4 x x' (Φ.H v)) : FilteredRingGrading.WittSubspacePointsNs4 (c.toConvexMeasureNs2184.convexMeasureDef_370 x) (c.toConvexMeasureNs2184.convexMeasureDef_370 x') (CoreArithmeticNs226 Φ c b' v) ∧
      tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' v) (c.toConvexMeasureNs2184.convexMeasureDef_370 x) = tensorLiouvilleDef_126 (Φ.H v) x - tensorLiouvilleDef_126 Φ.b x := by
  obtain ⟨o, -, kb'⟩ := convex_measure_prop_lem_1612 hc ho hb
  obtain ⟨polynomialRingsDef_150, coreArithmeticDef_776, -⟩ := convex_measure_eq_lem_402 _ o hH
  refine ⟨o.convex_measure_eq_lem_6714 polynomialRingsDef_150 kb', ?_⟩
  rw [CoreArithmeticNs226, convex_measure_eq_lem_500, o.convex_measure_eq_lem_5946 polynomialRingsDef_150 kb', convex_measure_eq_lem_500 (c.toConvexMeasureNs2184.convexMeasureDef_370 x), coreArithmeticDef_776, convex_measure_eq_lem_500 Φ.b]
  linarith [(hc.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (hc.polynomial_rings_prop_lem_2038 x), hc.integral_eq_lem_164 x]
theorem convex_measure_le_lem_1816 [IsAlgClosed K] (hM : M.mass_2 = 1) (hl : X.IsMatrixLinearEqPred1266 0 Φ.H₀) (t : ℝ≥0) :
    zmodDef_400 (fun s => Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0) ^ 2 ≤ zmodDef_400 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) ^ 2 +
      (p + 1) ^ 2 * (norm_integral_eq_of_measurable_lem Φ.b ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * t * tensorLiouvilleDef_126 Φ.b (X.f 0)) := by
  have h_card_subset_hyp_2 := core_arithmetic_eq_lem_16966 X 0
  have coreArithmeticDef_352 := convex_measure_eq_lem_5002 Φ hl
  obtain ⟨o, h_step_hyp_52062, kb'⟩ := convex_measure_prop_lem_1612 hc h_card_subset_hyp_2 coreArithmeticDef_352
  have o' := o.symm.smul t
  have par := fun {z} (k : FilteredRingGrading.WittSubspacePointsNs4 (c.toConvexMeasureNs2184.convexMeasureDef_370 (X.h 0)) (c.toConvexMeasureNs2184.convexMeasureDef_370 (X.f 0)) z) =>
    (o.symm.convex_measure_iff_lem_44.1 k).abs_eq_lem_10 t
  have polynomialRingsDef_192 := fun s => convex_measure_eq_lem_1446 Φ hc h_card_subset_hyp_2.symm coreArithmeticDef_352.symm (convex_measure_eq_lem_2166 Φ hl (matrix_linear_ne_zero_of_zmod_lem_20 s)).symm
  obtain ⟨h_step_hyp_30786, matrix_linear_eq_lem_1198⟩ := convex_measure_eq_zero_lem_826 o' hc.matrix_linear_eq_lem_3368 (par h_step_hyp_52062.symm) (par kb'.symm)
  have h_tendsto_hyp_68 : tensorLiouvilleDef_126 Φ.b (X.h 0) = tensorLiouvilleDef_126 Φ.H₀ (X.h 0) := by
    linarith [convex_measure_ne_zero_lem_66 Φ hl, (h_card_subset_hyp_2.polynomial_rings_iff_lem_330 _).1 coreArithmeticDef_352, (h_card_subset_hyp_2.polynomial_rings_iff_lem_330 _).1 hl]
  have key : ∀ s, c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0) =
      CoreArithmeticNs226 Φ c b' (absZmodDef_34 s) ⊞₂ (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b ⊞₂ t • c.toConvexMeasureNs2184.convexMeasureDef_370 (X.h 0)) := fun s => by
    rw [convex_measure_eq_lem_5672, convex_measure_eq_lem_6384, ← convex_measure_eq_lem_7700 Φ hc (absZmodDef_34 s), ConvexMeasureNs1122.convex_measure_eq_lem_18 o' (par (polynomialRingsDef_192 s).1) (par h_step_hyp_52062.symm)]
    rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064,
      (convex_measure_eq_lem_402 _ o (convex_measure_eq_lem_2166 Φ hl (matrix_linear_ne_zero_of_zmod_lem_20 s))).2.2]
  have hn : norm_integral_eq_of_measurable_lem (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b ⊞₂ t • c.toConvexMeasureNs2184.convexMeasureDef_370 (X.h 0)) ^ 2 =
      norm_integral_eq_of_measurable_lem Φ.b ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * t * tensorLiouvilleDef_126 Φ.b (X.f 0) := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_2442, convex_measure_eq_lem_6884, convex_measure_eq_lem_2442, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b),
      hc.integral_eq_lem_164, convex_measure_eq_lem_500 (X.h 0), (convex_measure_eq_lem_916 h_card_subset_hyp_2).1]
    linear_combination 2 * (t : ℝ) * (h_card_subset_hyp_2.polynomial_rings_iff_lem_330 _).1 coreArithmeticDef_352
  have e1 := convex_measure_eq_of_sum_zmod_lem_2 ((convex_measure_eq_lem_6134 c.toConvexMeasureNs2184).trans hM) (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) h_step_hyp_30786
    (fun s => (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h_step_hyp_30786).2 (matrix_linear_eq_lem_1198 _ (par (polynomialRingsDef_192 s).1)
      (hc.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 (convex_measure_eq_lem_3040 Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 o' (par h_step_hyp_52062.symm) (par (polynomialRingsDef_192 s).1), convex_measure_ne_zero_lem_58 Φ hc (matrix_linear_ne_zero_of_zmod_lem_20 s),
        convex_measure_eq_lem_5064, (polynomialRingsDef_192 s).2, convex_measure_eq_lem_3642 Φ (convex_measure_eq_lem_6948 X) (matrix_linear_ne_zero_of_zmod_lem_20 s), h_tendsto_hyp_68]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_of_zmod_lem_152 hM _ _) 2
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
