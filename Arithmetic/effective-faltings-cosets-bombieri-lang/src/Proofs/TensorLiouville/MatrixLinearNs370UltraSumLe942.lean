module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart4
import Proofs.TensorLiouville.ConvexMeasureNs1196CoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)
theorem sum_le_lem_942 {V : CoreArithmeticNs2402 M} (h : tensorLiouvilleDef_126 V (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 V (z v)) (a : ℝ) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (V.step a)) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (V.step a)) (z v) :=
  FilteredRingGrading.sum_le_lem_886 N (fun _ => ConvexMeasureNs1196.sum_le_lem_164 p N z s _) (sum_mem_lem_2038 p N z s) h a
theorem tensor_liouville_eq_of_sum_lem_6 (C : M.ConvexMeasureClassesNs)
    (h : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c j)) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (C.c j)) (z v)) :
    C.convex_measure_eq_lem_2172 (convexMeasureDef_844 p N z s) = convexMeasureDef_844 p N (fun v => C.convex_measure_eq_lem_2172 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := matrix_linear_iff_lem_1056 C
  refine FilteredRingGrading.convex_measure_le_lem_550 (ConvexMeasureNs1196.convex_measure_le_of_sum_lem_40 p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.convex_measure_eq_lem_2172 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := fun x => FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ x
  simp only [sum_mem_lem_2038, mean, le_refl]
theorem tensor_liouville_le_lem_218 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : AbelianHeightsNs22 M, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ →
    dist (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) s) (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := ConvexMeasureNs1196.convex_measure_exists_lem_492 N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → CoreArithmeticNs2402 M, w = fun v => (z v).convex_measure_le_lem_8 A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (w v)) := ⟨_, rfl⟩
  have constantZero : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => convex_measure_eq_zero_lem_728 _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (sum_eq_zero_lem_60 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => tensor_liouville_le_lem_182 _ _ _ _ _)
  have h₂ := (tensor_liouville_le_lem_182 ⊤ O le_top _ _).trans (sum_eq_zero_lem_60 p N z w s)
  have h₃ : dist (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N w s)) (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((ConvexMeasureNs1196.card_sum_le_lem_34 p N w s A.coe_nonneg (fun v _ => hw ▸ FilteredRingGrading.convex_measure_prop_lem_1338 _ _) O).trans ?_)
    have root : √(ConvexMeasureNs826.matrixLinearDef_900 O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (ConvexMeasureNs826.matrixLinearDef_900 O)]
  have h₄ := dist_triangle4 (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) s)
    (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (w v)) s) (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N w s)) (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem card_sum_le_lem_94 (A : ℝ≥0) : dist (convexMeasureDef_844 p N z s) ((convexMeasureDef_844 p N z s).convex_measure_le_lem_8 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).convex_measure_le_lem_8 A) := by
  have computable_exists_lem_38 : (convexMeasureDef_844 p N (fun v => (z v).convex_measure_le_lem_8 A) s).ConvexMeasureNs78 (N.card * A : ℝ≥0) := by
    simpa using ConvexMeasureNs1196.card_eq_lem_474 p N (fun v => (z v).convex_measure_le_lem_8 A) s fun v _ => FilteredRingGrading.convex_measure_prop_lem_1338 (z v) A
  exact (FilteredRingGrading.convex_measure_le_lem_3614 computable_exists_lem_38).trans (mul_le_mul_of_nonneg_left (sum_eq_zero_lem_60 p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {M' : ConvexMeasureNs826.{0} K} (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass_2 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem tensor_liouville_eq_lem_26 (hx : ∀ v ∈ N, TensorLiouvilleNs82 𝒰 (x v)) : TensorLiouvilleNs82 𝒰 fun i => convexMeasureDef_844 p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := tensor_liouville_eventually_lem_76 N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (card_sum_le_lem_94 p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem tensor_liouville_eq_lem_598 (hx : ∀ v ∈ N, TensorLiouvilleNs82 𝒰 (x v)) (y : OnePoint K → CoreArithmeticNs2402 M') (hy : ∀ v ∈ N, TensorLiouvilleNs88 U (x v) (y v)) :
    TensorLiouvilleNs88 U (fun i => convexMeasureDef_844 p N (fun v => x v i) s) (convexMeasureDef_844 p N y s) := by
  obtain ⟨H, hH⟩ := (tensor_liouville_eq_lem_26 p N s hC x hx).convex_measure_exists_lem_228 U hC
  suffices h : ∀ ε > 0, dist H (convexMeasureDef_844 p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, sum_ne_zero_of_abs_lem⟩ := ConvexMeasureNs1196.witt_subspace_le_of_matrix_zmod_lem p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have CoreArithmeticNs3418 : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (tensor_liouville_eventually_lem_28 fun i => ConvexMeasureNs1196.convex_measure_prop_lem_190 (hw v i)).convex_measure_exists_lem_228 U hC
  have lim := ConvexMeasureNs1196.tensor_liouville_eq_lem_808 p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at sum_ne_zero_of_abs_lem lim
  have tensor_liouville_eq_lem_620 : ∀ v, TensorLiouvilleNs82 𝒰 fun i => Q • w v i := fun v =>
    tensor_liouville_eventually_lem_28 (R := Q * R) fun i => (ConvexMeasureNs1196.convex_measure_prop_lem_190 (hw v i)).smul Q
  have h₁ : dist H (convexMeasureDef_844 p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.integral_le_lem hC (tensor_liouville_eq_lem_26 p N s hC x hx) (tensor_liouville_eq_lem_26 p N s hC _ fun v _ => tensor_liouville_eq_lem_620 v) lim <| sum_ne_zero_of_abs_lem.mono fun i hi =>
      (sum_eq_zero_lem_60 p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (convexMeasureDef_844 p N y s) (convexMeasureDef_844 p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (sum_eq_zero_lem_60 p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v core_arithmetic_eq_lem_15176 =>
      (hy v core_arithmetic_eq_lem_15176).integral_le_lem hC (hx v core_arithmetic_eq_lem_15176) (tensor_liouville_eq_lem_620 v) ((hW v).smul CoreArithmeticNs3418) (sum_ne_zero_of_abs_lem.mono fun i hi => hi v core_arithmetic_eq_lem_15176)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (convexMeasureDef_844 p N y s) (convexMeasureDef_844 p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.PlacedTensorLiouville.ConvexMeasureNs2026.tensor_liouville_iff_lem_80 {x : ∀ i, (M i).F} (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (y : M'.F) : TensorLiouvilleNs88 U x y ↔ y = U.convexMeasureDef_2 x := by
  have key : ∀ A : ℝ → (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.IsSubmoduleIffPred fun i => (x i).step b := fun A hA b => by
    rw [show A b = CoreArithmeticNs170.IsSubmoduleIffPred52 fun i => (x i).step b from CoreArithmeticNs170.Sub.ext fun w => (hA b w).trans CoreArithmeticNs170.submodule_iff_lem_84.symm]; rfl
  constructor
  · intro h
    refine FilteredRingGrading.ext (funext fun a => ?_)
    rw [h (fun b => CoreArithmeticNs170.IsSubmoduleIffPred52 fun i => (x i).step b) (fun _ _ => CoreArithmeticNs170.submodule_iff_lem_84) a, (U.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx]
    rfl
  · rintro rfl A hA a
    rw [(U.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx]
    simp only [key A hA, ConvexMeasureNs826.TensorLiouvilleNs12.mono_eq_lem_128]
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
  simp only [U.tensor_liouville_eq_lem_750]
  rw [tensor_liouville_eq_lem_836 p N s U (fun i => (C i).core_arithmetic_le_of_poly_lem_2.mass_2.le) (fun v i => (C i).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (z v))
    fun v _ => ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 _ _]
  congr 1
  funext i
  refine tensor_liouville_eq_of_sum_lem_6 p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul, sum_mem_lem_2038, le_refl]
  · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, Finset.sum_const_zero, le_refl]
  · exact sum_le_lem_942 p N z s h t
end PlacedTensorLiouville.MatrixLinearNs370
