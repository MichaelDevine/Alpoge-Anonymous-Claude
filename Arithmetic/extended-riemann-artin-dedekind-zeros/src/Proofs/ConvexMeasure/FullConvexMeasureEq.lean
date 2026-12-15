module
public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
import Proofs.ConvexMeasure.IsSaturatedConvexMeasureEq
import Proofs.ConvexMeasure.IsSaturatedArtinGalois2486
import Proofs.ConvexMeasure.IsSaturatedConvexMeasureZmodPart2
import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

private theorem convex_measure_eq_lem_6786 {r n : ℕ} {x y : (towerBound → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : IsConvexMeasureLePred118 δ x y) (hle : δ ≤ δ') : IsConvexMeasureLePred118 δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem sum_eq_of_zmod_lem_30 {σ : Type} [Fintype σ] [DecidableEq σ] (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E) (IsMvpolyPolyIdealEqZeroPred12 W E) = ∑ α, AnalyticZeroFree.Cone.mass_2 p n (A α) := by
  classical
  have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 fun ω => E ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 hE).1 α
  have h_step_hyp_46074 : ∀ α, IsConvexMeasureEqPred184 (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have h_sum_hyp_258 : ∀ α, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) = AnalyticZeroFree.Cone.mass_2 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := AnalyticZeroFree.Cone.core_arithmetic_exists_lem_244 hE (h_eq_hyp_4118 α) (h_step_hyp_46074 α)
    rw [convex_measure_eq_lem_5488 h₂ h₁]
    exact AnalyticZeroFree.Cone.convex_measure_eq_lem_1614 S (hA α) (h_eq_hyp_4118 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, ConvexMeasureConeNs2 E (AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) :=
    fun α _ => ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (hA α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)).mono (h_step_hyp_46074 α)
  have h := (AnalyticZeroFree.Cone.convex_measure_eq_lem_894 hE (fun α => AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) _ hfix).2
  rw [convex_measure_eq_lem_500]
  show tensorLiouvilleDef_126 _ (core_arithmetic_prop_lem_1546 Finset.univ fun α => AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) = _
  rw [core_arithmetic_prop_lem_1546, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_sum_hyp_258 α

private theorem convex_measure_le_lem_4248 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    CoreArithmeticNs1482 r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold CoreArithmeticNs1482
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem convex_measure_le_lem_3878 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    core_arithmetic_eq_lem_18000 r k (CoreArithmeticNs1482 r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold core_arithmetic_eq_lem_18000
  split_ifs
  · exact convex_measure_le_lem_4248 r k f _ j μ
  · positivity

private theorem convex_measure_le_lem_2958 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    convexMeasureDef_206 r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold convexMeasureDef_206
  exact Finset.sup_le fun k' _ => convex_measure_le_lem_3878 r k' f i j μ

private theorem convex_measure_le_lem_4232 (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    IsPolynomialRingsExistsPred124 r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold IsPolynomialRingsExistsPred124
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem convex_measure_eq_lem_7524 (r : ℕ) (f : ℝ → ℕ) : convexMeasureDef_206 r 0 f = core_arithmetic_eq_lem_18000 r 0 (CoreArithmeticNs1482 r (r - 0) 0 f) := by
  funext i j μ
  simp only [convexMeasureDef_206, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem convex_measure_eq_lem_760 (r k : ℕ) (f : ℝ → ℕ) :
    convexMeasureDef_206 r (k + 1) f = fun i j μ =>
      max (convexMeasureDef_206 r k f i j μ) (core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [convexMeasureDef_206]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem convex_measure_prop_of_zmod_lem_298 (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : CoreArithmeticNs2290 p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (h_mem_hyp_1110 : ∀ k ≤ r, IsConvexMeasureLePred118 δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (core_arithmetic_eq_lem_18000 r k (CoreArithmeticNs1482 r (r - k) k f))) (core_arithmetic_eq_lem_134 S n ϖ r 0 f))
    (h0 : ∀ E : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (core_arithmetic_eq_lem_134 S n ϖ r 0 f E)) ≤ δ)
    {E : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    dist (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) + norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) + norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (core_arithmetic_eq_lem_134 S n ϖ r 0 f) := convex_measure_prop_lem_1542 (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → IsConvexMeasureLePred118 (((k : ℝ) + 1) * δ) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_206 r k f)) (core_arithmetic_eq_lem_134 S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [convex_measure_eq_lem_7524]
      convert h_mem_hyp_1110 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro h_le_hyp_5810
      obtain ⟨c, hc, mvpoly_poly_ideal_exists_lem_42, h_step_hyp_8128⟩ := measurable_le_lem_56 (r := r) hf (k := k) (by omega)
      have hmax := convex_measure_prop_of_measurable_zmod_lem_14 S hW (ξ₁ := convexMeasureDef_206 r k f) (ξ₂ := core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f))
        (convex_measure_eq_lem_6196 hf) (convex_measure_le_lem_3550 (convex_measure_eq_lem_3920 hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => convex_measure_le_lem_2958 r k f α i μ) (fun α i μ _ => convex_measure_le_lem_3878 r (k + 1) f α i μ)
        hc mvpoly_poly_ideal_exists_lem_42 h_step_hyp_8128 hh (ih (by omega)) (h_mem_hyp_1110 (k + 1) h_le_hyp_5810)
      rw [convex_measure_eq_lem_760]
      convert hmax using 1
      push_cast
      ring
  have hT : IsConvexMeasureLePred118 (((r : ℝ) + 1) * δ) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f)) (core_arithmetic_eq_lem_134 S n ϖ r 0 f) := by
    have h_eq_hyp_9734 : convexMeasureDef_206 r r f = IsPolynomialRingsExistsPred124 r f := funext fun i => funext fun j => funext fun μ => convex_measure_eq_lem_4404 i j μ
    have := key r le_rfl
    rwa [h_eq_hyp_9734] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have prop_fld_1140 : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have h_step_hyp_39022 : IsConvexMeasureLePred118 (((r : ℝ) + 1) * δ) (core_arithmetic_eq_lem_134 S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E :=
    convex_measure_eq_lem_6786 (convex_measure_eq_lem_4438 S hW hp hn hϖ hf) prop_fld_1140
  have h_deriv_hyp_28 : ∀ E : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (core_arithmetic_eq_lem_134 S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have h_eq_hyp_1326 := convex_measure_prop_of_zmod_lem_86 S hW (b := IsPolynomialRingsExistsPred124 r f) (convex_measure_eq_lem_6300 hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => convex_measure_le_lem_4232 r f α i μ) hh prop_fld_1140 hT h_step_hyp_39022 h_deriv_hyp_28 hE
  have hm : tensorLiouvilleDef_126 (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (IsMvpolyPolyIdealEqZeroPred12 W E) = tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) (IsMvpolyPolyIdealEqZeroPred12 W E) := by
    rw [convex_measure_eq_of_zmod_lem_596 S hW hp hn hϖ hf hE, sum_eq_of_zmod_lem_30 S (convex_measure_eq_lem_6300 hf) hE, ← measurable_eq_lem_74 (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at h_eq_hyp_1326
  rw [dist_comm]
  convert h_eq_hyp_1326 using 1
  push_cast
  ring

end ArtinDedekindLSeries.Full
