module

public import Proofs.ConvexMeasure.MatrixLinearNs370DetNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs2096IntegralLeIntegrable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs2096
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.mass_2 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem inj_le_lem_34 (σ) : 0 ≤ injDef_38 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [inj_eq_zero_lem_20 hM h]
    exact mul_nonneg (sq_nonneg _) (convex_measure_le_lem_2296 _)
  · rw [inj_eq_zero_lem_10 hM h]
omit [Nonempty ι] in
theorem convex_measure_eq_lem_3816 (σ s) : ConvexMeasureExactNs (injDef_116 hM ν ϑ r z σ s) (r * ϑ) := inj_abs_eq_lem_30 hM σ s
omit [Nonempty ι] in
theorem inj_lt_lem_38 (σ s s') : norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) = norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)]
    simp only [sum_eq_of_inj_lem_12 hM h, sum_eq_of_inj_lem_22 hM h, convex_measure_eq_lem_3324]
  · rw [inj_eq_zero_lem_30 hM h, inj_eq_zero_lem_30 hM h]
omit [Nonempty ι] in
theorem convex_measure_le_of_inj_lem_2 (val_fld_2606 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ)) (hu : ∀ i a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((z i).step a)) u = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z₀.step a)) u) (s : K) :
    tensorLiouvilleDef_126 z₀ u ≤ tensorLiouvilleDef_126 (injDef_116 hM ν ϑ r z σ s) u := by
  have pos := ConvexMeasureNs2026.nat_deg_exists_lem_2 (injDef_84 _ h (convexMeasureDef_462 ϑ r z σ)) _ (convex_measure_ne_zero_lem_80 s) u
  rw [convex_measure_prop_of_sum_lem_56 val_fld_2606 h₀, convex_measure_eq_lem_500 (injDef_116 hM ν ϑ r z σ s), core_arithmetic_eq_of_inj_lem_12 hM h, convex_measure_eq_lem_500 u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem convex_measure_eq_of_inj_lem_36 (val_fld_2606 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem = z₀.integrable_integral_eq_of_tendsto_lem := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have IsConvexMeasureLePred64 := convex_measure_prop_of_sum_lem_56 val_fld_2606 h₀ (FilteredRingGrading.const 1)
  simp only [FilteredRingGrading.card_sum_eq_lem_40, convex_measure_eq_lem_500 _ (FilteredRingGrading.const 1), FilteredRingGrading.convex_measure_eq_lem_1096, FilteredRingGrading.convex_measure_eq_lem_3758, hm, one_mul, mul_one] at IsConvexMeasureLePred64
  rw [sum_eq_of_inj_lem_22 hM h, IsConvexMeasureLePred64]
  simp only [convexMeasureDef_462, convexMeasureDef_528, hu]
  rfl

private theorem sum_le_lem_1490 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem core_arithmetic_le_lem_2208 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem convex_measure_le_lem_1826 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 hM ν ϑ r z σ (ν i))) + injDef_38 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (core_arithmetic_le_lem_1578 hM val_fld_2606 hν hz).trans (sum_le_lem_1490 (by norm_num) (tendsto_eq_zero_lem_4 hν) hπ)
theorem inj_le_lem_8 (L : ConvexMeasureNs832 M hM) (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) {ξ : FilteredRingGrading L.S} (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injDef_116 hM ν ϑ r z σ s) (L.artin_galois_eventually_lem_124 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := tendsto_eq_zero_lem_4 hν
  have hπ₁ := core_arithmetic_le_lem_2208 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := inj_le_lem_2 val_fld_2606 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (sum_le_lem_1490 (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : ConvexMeasureNs826.{0} K} (hN : N.mass_2 = 1) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)

omit [Infinite K] in
private theorem convex_measure_eq_lem_2140 (x y : M.F) : dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) = dist x y :=
  FilteredRingGrading.convex_measure_eq_lem_2182 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem convex_measure_eq_of_inj_lem_28 (val_fld_2606 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injDef_116 hN ν ϑ r (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) σ s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s) := by
  have hom := ConvexMeasureNs2026.convex_measure_prop_lem_110 φ hφ (injDef_84 _ h (convexMeasureDef_462 ϑ r z σ))
    (injDef_84 _ h (convexMeasureDef_462 ϑ r (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [core_arithmetic_eq_of_inj_lem_84 hN h, core_arithmetic_eq_of_inj_lem_84 hM h, hom]
    ext1
    funext a
    simp only [ConvexMeasureNs826.matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_2606.ne', FilteredRingGrading.convex_measure_eq_lem_466]
  · ext1
    funext a
    change (FilteredRingGrading.propIndicator (φ.app Unit (convexMeasureDef_462 ϑ r z σ v))).step a = φ.app Unit ((FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)).step a)
    simp only [FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem core_arithmetic_eventually_of_abs_lem (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := core_arithmetic_le_lem_2208 two_ne_zero (by norm_num) (tendsto_eq_zero_lem_4 hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * schemes_curves_prop_lem_1272 ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, schemes_curves_prop_lem_1272 ν σ) ≤ 1 / 4 := (core_arithmetic_le_lem_3548 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [schemes_curves_prop_lem_1272, h] using hσ⟩
  · simp only [schemes_curves_prop_lem_1272, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem convex_measure_le_lem_4220 (L : ConvexMeasureNs832 M hM) (L' : ConvexMeasureNs832 N hN) (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ))
    (hz' : ∀ i, IsConvexMeasureEqPred84 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) ϑ (r * ϑ)) {ξ : FilteredRingGrading L.S} {val_fld_48 : FilteredRingGrading L'.S} (hξ : L.ConvexMeasureNs24 ν ϑ z ξ)
    (h_step_hyp_30254 : L'.ConvexMeasureNs24 ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) val_fld_48) (s : K) :
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) (L'.artin_galois_eventually_lem_124 s val_fld_48) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := inj_le_lem_8 hM L val_fld_2606 hν hπ hz hξ
  obtain ⟨e', h_step_hyp_3376, e₁', e₂'⟩ := inj_le_lem_8 hN L' val_fld_2606 hν hπ hz' h_step_hyp_30254
  obtain ⟨σ, h, hσ⟩ := core_arithmetic_eventually_of_abs_lem hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (h_step_hyp_3376 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← convex_measure_eq_lem_2140 φ hφ] at h₁
  rw [convex_measure_eq_of_inj_lem_28 hM hN φ hφ val_fld_2606 h] at h₂
  refine (dist_triangle_left _ _ (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) -
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s)) (L'.artin_galois_eventually_lem_124 s val_fld_48))]
end Compare

omit hM in
private theorem convex_measure_exists_lem_404 {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM) (val_fld_2606 : (0 : ℝ) < ϑ) (hν : CoreArithmeticNs48 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, ConvexMeasureExactNs (z i) R) {ξ : FilteredRingGrading L.S}
    (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) : ∃ ζ, L.ConvexMeasureNs24 ν ϑ (fun i => (z i).convex_measure_prop_lem ϑ 0 val_fld_2606) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have hπ₀ := tendsto_eq_zero_lem_4 hν
  have hπ₁ := core_arithmetic_le_lem_2208 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν val_fld_2606 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (convex_measure_eq_lem_3364 val_fld_2606 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.IsSumZmodLePred8 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) val_fld_2606 (z i)

theorem convex_measure_prop_lem_452 {N : ConvexMeasureNs826.{0} K} (hN : N.mass_2 = 1) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (L : ConvexMeasureNs832 M hM) (L' : ConvexMeasureNs832 N hN)
    (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, ConvexMeasureExactNs (z i) R) {ξ : FilteredRingGrading L.S} {val_fld_48 : FilteredRingGrading L'.S} (hξ : L.ConvexMeasureNs24 ν ϑ z ξ)
    (h_step_hyp_30254 : L'.ConvexMeasureNs24 ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) val_fld_48) (s : K) :
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) (L'.artin_galois_eventually_lem_124 s val_fld_48) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := val_fld_2606
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, ConvexMeasureExactNs (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := convex_measure_exists_lem_404 L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := convex_measure_exists_lem_404 L' pos hν hπ hr' hz' h_step_hyp_30254
  have IsConvexMeasureLePred64 := convex_measure_le_lem_4220 hM hN φ hφ L L' val_fld_2606 hν hπ (by exact_mod_cast hr₁)
    (fun i => convex_measure_eq_lem_3364 pos (hz i) hr') (fun i => convex_measure_eq_lem_3364 pos (hz' i) hr') hζ hζ' s
  have h₁ := (convex_measure_eq_lem_2140 φ hφ _ _).trans_le ((L.convex_measure_iff_lem_216 s ξ ζ).trans d)
  have h₂ := (L'.convex_measure_iff_lem_216 s val_fld_48 ζ').trans d'
  have h₃ := dist_triangle4_right (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) (L'.artin_galois_eventually_lem_124 s val_fld_48) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ζ)) (L'.artin_galois_eventually_lem_124 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
