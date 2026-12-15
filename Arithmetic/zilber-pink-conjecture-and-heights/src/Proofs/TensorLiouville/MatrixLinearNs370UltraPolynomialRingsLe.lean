module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2
import Proofs.TensorLiouville.ConvexMeasureNs1196CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)

private theorem polynomial_rings_le_lem_370 {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem sum_le_lem_942 {V : CoreArithmeticNs2402 M} (h : tensorLiouvilleDef_126 V (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 V (z v)) (a : ℝ) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (V.step a)) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (V.step a)) (z v) :=
  FilteredRingGrading.sum_le_lem_886 N (fun _ => ConvexMeasureNs1196.sum_le_lem_164 p N z s _) (sum_mem_lem_2038 p N z s) h a
theorem tensor_liouville_eq_of_sum_lem_6 (C : M.ConvexMeasureClassesNs)
    (h : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c j)) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c j)) (z v)) :
    C.convex_measure_eq_lem_2172 (convexMeasureDef_844 p N z s) = convexMeasureDef_844 p N (fun v => C.convex_measure_eq_lem_2172 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := matrix_linear_iff_lem_1056 C
  have hm : ∀ x : M.F, (C.convex_measure_eq_lem_2172 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := fun x => FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ x
  refine FilteredRingGrading.convex_measure_le_lem_930 (fun a => ConvexMeasureNs1196.convex_measure_le_of_sum_lem_40 p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.convexMeasureDef_832 Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, sum_mem_lem_2038, le_refl]
theorem tensor_liouville_le_lem_218 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : AbelianHeightsNs22 M, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ →
    dist (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) s) (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := ConvexMeasureNs1196.convex_measure_exists_lem_492 N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, norm_integral_eq_of_measurable_lem ((z v).convex_measure_le_lem_8 A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => convex_measure_eq_zero_lem_728 ((z v).convex_measure_le_lem_8 A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(ConvexMeasureNs826.matrixLinearDef_900 O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (ConvexMeasureNs1196.card_sum_le_lem_34 p N (fun v => (z v).convex_measure_le_lem_8 A) s A.coe_nonneg
    (fun v _ => FilteredRingGrading.convex_measure_prop_lem_1338 (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (sum_eq_zero_lem_60 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) (fun v => poly_coeff_mem_lem_8 ⊤ O le_top ((z v).convex_measure_le_lem_8 A)) s).trans
    (Finset.sum_le_sum fun v _ => tensor_liouville_le_lem_182 ⊤ O le_top (z v) ((z v).convex_measure_le_lem_8 A))
  have h3 := (tensor_liouville_le_lem_182 ⊤ O le_top _ _).trans (sum_eq_zero_lem_60 p N (fun v => (z v).convex_measure_le_lem_8 A) z s)
  simp only [dist_comm ((z _).convex_measure_le_lem_8 A)] at h3
  linarith [dist_triangle4 (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) s)
    (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top ((z v).convex_measure_le_lem_8 A)) s) (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N (fun v => (z v).convex_measure_le_lem_8 A) s))
    (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z s)), dist_comm (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top ((z v).convex_measure_le_lem_8 A)) s)
    (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N (fun v => (z v).convex_measure_le_lem_8 A) s))]
theorem card_sum_le_lem_94 (A : ℝ≥0) : dist (convexMeasureDef_844 p N z s) ((convexMeasureDef_844 p N z s).convex_measure_le_lem_8 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).convex_measure_le_lem_8 A) := by
  have hw : (convexMeasureDef_844 p N (fun v => (z v).convex_measure_le_lem_8 A) s).ConvexMeasureNs78 ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact ConvexMeasureNs1196.card_eq_lem_474 p N _ s fun v _ => FilteredRingGrading.convex_measure_prop_lem_1338 (z v) A
  exact (FilteredRingGrading.convex_measure_le_lem_3614 hw).trans (by gcongr; exact sum_eq_zero_lem_60 p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {M' : ConvexMeasureNs826.{0} K} (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass_2 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem tensor_liouville_eq_lem_26 (hx : ∀ v ∈ N, TensorLiouvilleNs82 𝒰 (x v)) : TensorLiouvilleNs82 𝒰 fun i => convexMeasureDef_844 p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := tensor_liouville_eventually_lem_76 N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (card_sum_le_lem_94 p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact polynomial_rings_le_lem_370 hε _
theorem tensor_liouville_eq_lem_598 (hx : ∀ v ∈ N, TensorLiouvilleNs82 𝒰 (x v)) (y : OnePoint K → CoreArithmeticNs2402 M') (hy : ∀ v ∈ N, TensorLiouvilleNs88 U (x v) (y v)) :
    TensorLiouvilleNs88 U (fun i => convexMeasureDef_844 p N (fun v => x v i) s) (convexMeasureDef_844 p N y s) := by
  obtain ⟨L, hL⟩ := TensorLiouvilleNs82.convex_measure_exists_lem_228 U hC (tensor_liouville_eq_lem_26 p N s hC x hx)
  suffices e : L = convexMeasureDef_844 p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, h_step_hyp_47996⟩ := ConvexMeasureNs1196.witt_subspace_le_of_matrix_zmod_lem p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have h_step_hyp_32432 : ∀ v, TensorLiouvilleNs82 𝒰 (w v) := fun v => tensor_liouville_eventually_lem_28 fun i => ConvexMeasureNs1196.convex_measure_prop_lem_190 (hw v i)
  have h_step_hyp_31914 : ∀ v, TensorLiouvilleNs82 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    tensor_liouville_eventually_lem_28 (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (ConvexMeasureNs1196.convex_measure_prop_lem_190 (hw v i)).smul _
  choose y' hy' using fun v => TensorLiouvilleNs82.convex_measure_exists_lem_228 U hC (h_step_hyp_32432 v)
  have d1 : dist L (convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine TensorLiouvilleNs88.integral_le_lem hC (tensor_liouville_eq_lem_26 p N s hC x hx) (tensor_liouville_eq_lem_26 p N s hC _ fun v _ => h_step_hyp_31914 v) hL
      (ConvexMeasureNs1196.tensor_liouville_eq_lem_808 p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (h_step_hyp_47996.mono fun i hi => ?_)
    refine (sum_eq_zero_lem_60 p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (convexMeasureDef_844 p N y s) ≤ N.card * δ := by
    refine (sum_eq_zero_lem_60 p N _ _ s).trans
      ((Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact TensorLiouvilleNs88.integral_le_lem hC (hx v core_arithmetic_eq_lem_15176) (h_step_hyp_31914 v) (hy v core_arithmetic_eq_lem_15176) ((hy' v).smul hc) (h_step_hyp_47996.mono fun i hi => hi v core_arithmetic_eq_lem_15176)
  linarith [dist_triangle L (convexMeasureDef_844 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (convexMeasureDef_844 p N y s),
    polynomial_rings_le_lem_370 hε N.card]
omit hC [Infinite K] in
theorem _root_.PlacedTensorLiouville.ConvexMeasureNs2026.tensor_liouville_iff_lem_80 {x : ∀ i, (M i).F} (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (y : M'.F) : TensorLiouvilleNs88 U x y ↔ y = U.convexMeasureDef_2 x := by
  have h : TensorLiouvilleNs88 U x (U.convexMeasureDef_2 x) := tensor_liouville_iff_lem_44.2 fun a => (U.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx a
  exact ⟨fun h' => h'.convex_measure_mem_lem_14 h, fun e => e ▸ h⟩
theorem tensor_liouville_eq_lem_836 (hx : ∀ v ∈ N, FilteredRingGrading.TensorLiouvilleNs82 𝒰 (x v)) :
    convexMeasureDef_844 p N (fun v => U.convexMeasureDef_2 (x v)) s = U.convexMeasureDef_2 fun i => convexMeasureDef_844 p N (fun v => x v i) s :=
  (tensor_liouville_iff_lem_80 U (tensor_liouville_eq_lem_26 p N s hC x hx) _).1
    (tensor_liouville_eq_lem_598 p N s U hC x hx _ fun v core_arithmetic_eq_lem_15176 => (tensor_liouville_iff_lem_80 U (hx v core_arithmetic_eq_lem_15176) _).2 rfl)
end Ultra
theorem tensor_liouville_eq_of_sum_lem_12 {I : Type} {𝒰 : Ultrafilter I} (C : I → M.ConvexMeasureClassesNs) {M' : ConvexMeasureNs826.{0} K}
    (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 (fun i => (C i).matrixLinearDef_1292) M') {V : CoreArithmeticNs2402 M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : tensorLiouvilleDef_126 V (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 V (z v)) :
    (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 (convexMeasureDef_844 p N z s) =
      convexMeasureDef_844 p N (fun v => (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 (z v)) s := by
  have hgr : ∀ i, (C i).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (convexMeasureDef_844 p N z s) = convexMeasureDef_844 p N (fun v => (C i).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (z v)) s := fun i =>
    tensor_liouville_eq_of_sum_lem_6 p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [FilteredRingGrading.convex_measure_eq_lem_2104, sum_mem_lem_2038, le_refl]
      · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, Finset.sum_const_zero, le_refl]
      · exact sum_le_lem_942 p N z s h t
  have h_sum_hyp_258 : ∀ i, (C i).matrixLinearDef_1292.mass_2 ≤ M.mass_2 := fun i => by
    have hlg := (C i).core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 Unit ⊤; rw [(C i).core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_4392 Unit] at hlg; exact hlg.le
  rw [ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_750 U _ (convexMeasureDef_844 p N z s), funext hgr, ← tensor_liouville_eq_lem_836 p N s U h_sum_hyp_258 (fun v i => (C i).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (z v))
    fun v _ => ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 (𝒰 := 𝒰) (fun i => (C i).core_arithmetic_le_of_poly_lem_2) (z v)]
  exact convex_measure_eq_zero_lem_892 p N _ _ s fun v _ => (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_750 U _ (z v)).symm
end PlacedTensorLiouville.MatrixLinearNs370
