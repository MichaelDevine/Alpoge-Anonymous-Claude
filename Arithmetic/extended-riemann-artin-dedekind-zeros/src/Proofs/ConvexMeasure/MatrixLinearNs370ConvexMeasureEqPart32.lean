module
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
import Proofs.ConvexMeasure.ConvexMeasureNs534SetsConvexMeasureSetsPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs534
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
theorem convex_measure_eq_lem_220 {k : ℕ} (D : Data2 M k) (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : cardDef_78 N z R s = D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  exact (ConvexMeasureSetsNs.convex_measure_eq_lem_220 (nd := ⟨nd, inj_eq_lem_304 D hg⟩) hN z s R).trans
    (artin_galois_eq_lem_7720 _ (fun v => z (nd v)) R s D hg fun v => by rw [← hz v, ((D.int v).mono (hR v)).convex_measure_eq_lem_3002]).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)
private theorem tensor_liouville_eq_lem_22 : convexMeasureDef_844 p N z s = convexMeasureDef_170 p (cardDef_6 N) (fun v => z (cardDef_6 N v)) s := (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8 z s p
omit [Infinite K] in
theorem convex_measure_prop_of_zmod_lem_98 [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    matrix_linear_exists_of_poly_lem p e (linear_recurrence_le_lem (K := K) p v) = linear_recurrence_le_lem p v ∧ (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (linear_recurrence_le_lem (K := K) p v) = linear_recurrence_le_lem p v := by
  have up : (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (linear_recurrence_le_lem (K := K) p v) = linear_recurrence_le_lem p v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg some <| Function.iterate_fixed (f := ⇑(frobeniusEquiv K p))
        (by rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ZMod.pow_card]) e
  exact ⟨(congrArg (matrix_linear_exists_of_poly_lem p e) up).symm.trans (ConvexMeasureNs412.abs_eq_lem_716 ..), up⟩
theorem tendsto_mem_lem_6 : Tendsto (primeDef_116 (ConvexMeasureNs412.convexMeasureDef_12 K p) N z s) atTop (𝓝 (convexMeasureDef_844 p N z s)) := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_lem_2654, tensor_liouville_eq_lem_22]; exact tendsto_eq_lem_410 p ..
theorem convex_measure_iff_lem_100 {R : ℕ} (hz : ∀ v ∈ N, ConvexMeasureNs836 (z v) R) : convexMeasureDef_844 p N z s = cardDef_78 N z R s := by
  rw [tensor_liouville_eq_lem_22, (convex_measure_mem_lem_278 N).convex_measure_eq_lem_220]
  exact convex_measure_eq_lem_668 p _ _ s fun i => hz _ ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 i)
theorem convex_measure_eq_lem_7620 {k : ℕ} (D : Data2 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : convexMeasureDef_844 p N z s = D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  have hR : ∀ v, D.R v ≤ D.PolynomialRingsNs1248 := fun v => Finset.single_le_sum (by simp) (by simp)
  refine (convex_measure_iff_lem_100 p N z s fun v core_arithmetic_eq_lem_15176 => ?_).trans (convex_measure_eq_lem_220 D N z _ nd hN hg hz hR s)
  obtain ⟨i, rfl⟩ := (hN v).1 core_arithmetic_eq_lem_15176
  exact hz i ▸ (D.int i).mono (hR i)
theorem convex_measure_eq_zero_lem_892 (h : ∀ v ∈ N, z v = z' v) : convexMeasureDef_844 p N z s = convexMeasureDef_844 p N z' s := by
  simp only [tensor_liouville_eq_lem_22, h _ ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 _)]
theorem convex_measure_eq_lem_1262 {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    convexMeasureDef_844 p N' z s = convexMeasureDef_844 p N z s := by
  obtain ⟨e, hn, out⟩ := (convex_measure_mem_lem_278 N).core_arithmetic_exists_lem_738 (convex_measure_mem_lem_278 N') h
  rw [(convex_measure_mem_lem_278 N').convex_measure_eq_of_prime_lem_8 z s p, tensor_liouville_eq_lem_22]
  exact convex_measure_eq_lem_7702 p _ _ s e hn (by simp [hn]) fun w hw => h0 _ ((convex_measure_mem_lem_278 N').convex_measure_mem_lem_12 w) (out w hw)
theorem sum_eq_zero_lem_60 : dist (convexMeasureDef_844 p N z s) (convexMeasureDef_844 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [tensor_liouville_eq_lem_22, tensor_liouville_eq_lem_22, (convex_measure_mem_lem_278 N).sum_mem_lem_2]; exact tendsto_sum_le_lem p ..
theorem sum_eq_zero_lem_204 : convexMeasureDef_844 p N (fun _ => (0 : CoreArithmeticNs2402 M)) s = 0 := by
  rw [convex_measure_eq_lem_1262 p _ s (Finset.empty_subset N) fun _ _ _ => rfl, tensor_liouville_eq_lem_22]
  exact convex_measure_eq_zero_lem_1056 p ..
theorem sum_le_lem_898 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) := by
  simpa only [norm_integral_eq_of_measurable_lem, sum_eq_zero_lem_204] using sum_eq_zero_lem_60 p N z (fun _ => 0) s
theorem sum_le_lem_424 (u : CoreArithmeticNs2402 M) : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) u := by
  rw [tensor_liouville_eq_lem_22, (convex_measure_mem_lem_278 N).sum_mem_lem_2]; exact cont_sum_le_lem_2 p _ _ s u
theorem sum_mem_lem_2038 : (convexMeasureDef_844 p N z s).integrable_integral_eq_of_tendsto_lem = ∑ v ∈ N, (z v).integrable_integral_eq_of_tendsto_lem := by
  rw [tensor_liouville_eq_lem_22, (convex_measure_mem_lem_278 N).sum_mem_lem_2]; exact sum_eq_lem_1976 p ..
theorem convex_measure_eq_lem_1486 (s' : OnePoint K) : (convexMeasureDef_844 p N z s).schemes_curves_eq_lem_2 = (convexMeasureDef_844 p N z s').schemes_curves_eq_lem_2 := by
  rw [tensor_liouville_eq_lem_22, tensor_liouville_eq_lem_22]; exact convex_measure_le_lem_2796 p _ _ s s'
theorem convex_measure_le_lem_3820 (s' : OnePoint K) : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s') := by
  have h := congrArg (fun μ : Measure ℝ => ∫ a, a ^ 2 ∂μ) (convex_measure_eq_lem_1486 p N z s s')
  simp only [← FilteredRingGrading.integral_eq_lem_364] at h
  exact (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 h
theorem convex_measure_le_lem_1128 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (convexMeasureDef_844 p N z s).step a ≤ (convexMeasureDef_844 p N z' s).step a := by
  rw [tensor_liouville_eq_lem_22, tensor_liouville_eq_lem_22]
  exact sum_le_lem_1322 p _ _ _ s (fun i => h _ ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 i)) a
theorem sum_mem_lem_660 (c : OnePoint K → ℝ) :
    convexMeasureDef_844 p N (fun v => (z v).convex_measure_eq_lem_126 (c v)) s = (convexMeasureDef_844 p N z s).convex_measure_eq_lem_126 (∑ v ∈ N, c v) := by
  rw [tensor_liouville_eq_lem_22, tensor_liouville_eq_lem_22, (convex_measure_mem_lem_278 N).sum_mem_lem_2]; exact sum_eq_lem_1100 p _ _ s _
theorem inj_eq_lem_210 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : convexMeasureDef_844 p {a, b} z s = z a ⊞₂ z b := by
  let nd : Fin 2 ↪ OnePoint K := ⟨![a, b], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hr : ConvexMeasureSetsNs nd {a, b} := fun v => by simp [nd, Fin.exists_fin_two, @eq_comm _ v]; rfl
  rw [hr.convex_measure_eq_of_prime_lem_8]; exact convex_measure_eq_lem_5808 p ..
theorem convex_measure_eq_lem_750 (a : OnePoint K) : convexMeasureDef_844 p {a} z s = z a := by
  have hr : ConvexMeasureSetsNs (⟨fun _ => a, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ OnePoint K) {a} := fun v => by
    simp [@eq_comm _ v]; rfl
  rw [hr.convex_measure_eq_of_prime_lem_8]; exact convex_measure_eq_zero_lem_834 p ..
theorem convex_measure_eq_lem_3034 [DecidableEq (OnePoint K)] (e : ℕ) :
    convexMeasureDef_844 p (N.image (matrix_linear_exists_of_poly_lem p e)) (fun v => (p : ℝ≥0) ^ e • z ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e v)) (matrix_linear_exists_of_poly_lem p e s) =
      (p : ℝ≥0) ^ e • convexMeasureDef_844 p N z s := by
  have hr : ConvexMeasureSetsNs ((cardDef_6 N).trans (convexMeasureDef_408 (ConvexMeasureNs412.convexMeasureDef_12 K p) e)) (N.image (matrix_linear_exists_of_poly_lem p e)) := (convex_measure_mem_lem_278 N).convex_measure_prop_lem_12 _
  rw [hr.convex_measure_eq_of_prime_lem_8, tensor_liouville_eq_lem_22]
  simpa only [Function.Embedding.trans_apply, convexMeasureDef_408, Function.Embedding.coeFn_mk, ConvexMeasureNs412.abs_eq_lem_736, tendsto_eq_lem_176] using
    convex_measure_eq_lem_7560 p (cardDef_6 N) (fun i => z (cardDef_6 N i)) s e
theorem convex_measure_eq_of_zmod_lem_584 [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => (p : ℝ≥0) ^ e • z v) (matrix_linear_exists_of_poly_lem p e s) =
      (p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z s := by
  classical
  have hC : (C.map (linear_recurrence_le_lem p)).image (matrix_linear_exists_of_poly_lem p e) = C.map (linear_recurrence_le_lem (K := K) p) := by ext w; simp [convex_measure_prop_of_zmod_lem_98]
  rw [← convex_measure_eq_lem_3034, hC]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [(convex_measure_prop_of_zmod_lem_98 p e u).2]
theorem convex_measure_eq_lem_5206 [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    convexMeasureDef_844 p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = convexMeasureDef_844 p N z s := by
  have hr : ConvexMeasureSetsNs ((cardDef_6 N).trans ⟨_, MulAction.injective γ⟩) (N.image (γ • ·)) := (convex_measure_mem_lem_278 N).convex_measure_prop_lem_12 _
  rw [hr.convex_measure_eq_of_prime_lem_8, tensor_liouville_eq_lem_22]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, inv_smul_smul]
  exact convex_measure_eq_lem_6838 p _ _ s γ fun _ => rfl
theorem convex_measure_prop_lem_1358 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    convexMeasureDef_844 p N (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_844 p N z s) := by
  rw [tensor_liouville_eq_lem_22, tensor_liouville_eq_lem_22]; exact convex_measure_prop_lem_982 p _ _ s φ hφ
end PlacedTensorLiouville.MatrixLinearNs370
