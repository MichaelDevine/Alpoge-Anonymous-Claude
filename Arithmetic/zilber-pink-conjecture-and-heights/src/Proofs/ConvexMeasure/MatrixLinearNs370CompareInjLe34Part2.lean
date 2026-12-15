module

public import Proofs.MatrixLinear.MatrixLinearNs370DetNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs2096IntegralLeIntegrablePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs2096
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.mass_2 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem inj_le_lem_34 (σ) : 0 ≤ injDef_38 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [inj_eq_zero_lem_20 hM h]; exact mul_nonneg (sq_nonneg _) (convex_measure_le_lem_2296 _)
  · rw [inj_eq_zero_lem_10 hM h]
omit [Nonempty ι] in
theorem convex_measure_eq_lem_3816 (σ s) : ConvexMeasureExactNs (injDef_116 hM ν ϑ r z σ s) (r * ϑ) := inj_abs_eq_lem_30 hM σ s
omit [Nonempty ι] in
theorem inj_lt_lem_38 (σ s s') : norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) = norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 ?_
    rw [sum_eq_of_inj_lem_12 hM h, sum_eq_of_inj_lem_12 hM h, sum_eq_of_inj_lem_22 hM h, sum_eq_of_inj_lem_22 hM h, convex_measure_eq_lem_3324,
      convex_measure_eq_lem_3324]
  · rw [inj_eq_zero_lem_30 hM h, inj_eq_zero_lem_30 hM h]
omit [Nonempty ι] in
theorem convex_measure_le_of_inj_lem_2 (val_fld_2606 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ))
    (hu : ∀ i a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((z i).step a)) u = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z₀.step a)) u) (s : K) :
    tensorLiouvilleDef_126 z₀ u ≤ tensorLiouvilleDef_126 (injDef_116 hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      tensorLiouvilleDef_126 ((sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (ConvexMeasureNs2026.nat_deg_exists_lem_2 (injDef_84 (ν ∘ σ) h (convexMeasureDef_462 ϑ r z σ)) (s, 1) (convex_measure_ne_zero_lem_80 s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [convex_measure_prop_of_sum_lem_56 val_fld_2606 h₀ u, convex_measure_eq_lem_500 _ u, core_arithmetic_eq_of_inj_lem_12 hM h, convex_measure_eq_lem_500 u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem convex_measure_eq_of_inj_lem_36 (val_fld_2606 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem = z₀.integrable_integral_eq_of_tendsto_lem := by
  have witt_subspace_prop_lem_328 : val (⊤ : M.Sub Unit) = 1 := hM
  have e := convex_measure_prop_of_sum_lem_56 val_fld_2606 h₀ (FilteredRingGrading.propIndicator ⊤)
  simp only [FilteredRingGrading.convex_measure_eq_lem_1918, inf_top_eq, FilteredRingGrading.convex_measure_eq_lem_3758, witt_subspace_prop_lem_328] at e
  rw [convex_measure_eq_lem_500, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul] at e
  rw [sum_eq_of_inj_lem_22 hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem sum_le_lem_1490 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem core_arithmetic_le_lem_2208 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem abelian_heights_le_lem_48 (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := core_arithmetic_le_lem_2208 one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem convex_measure_le_lem_1826 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 hM ν ϑ r z σ (ν i))) + injDef_38 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (core_arithmetic_le_lem_1578 hM val_fld_2606 hν hz).trans (sum_le_lem_1490 (by norm_num) (tendsto_eq_zero_lem_4 hν) hπ)
theorem inj_le_lem_8 (L : ConvexMeasureNs832 M hM) (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) {ξ : FilteredRingGrading L.S} (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (injDef_116 hM ν ϑ r z σ s) (L.artin_galois_eventually_lem_124 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := tendsto_eq_zero_lem_4 hν
  obtain ⟨err, p, m, d⟩ := inj_le_lem_2 val_fld_2606 hν (abelian_heights_le_lem_48 hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (sum_le_lem_1490 (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : ConvexMeasureNs826.{0} K} (hN : N.mass_2 = 1) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
omit [Infinite K] in
private theorem convex_measure_eq_lem_2140 (x y : M.F) :
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) = dist x y :=
  (ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem convex_measure_eq_of_inj_lem_28 (val_fld_2606 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : injDef_116 hN ν ϑ r (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) σ s =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s) := by
  rw [core_arithmetic_eq_of_inj_lem_84 hN h, core_arithmetic_eq_of_inj_lem_84 hM h, sumDef_12,
    ConvexMeasureNs2026.convex_measure_prop_lem_110 φ hφ (injDef_84 (ν ∘ σ) h (convexMeasureDef_462 ϑ r z σ)) _ rfl
      (fun v => (FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ _).symm), ← ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]
  exact FilteredRingGrading.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem core_arithmetic_eventually_of_abs_lem (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! coeff_ne_zero_of_val_lem
  have low : ∀ σ, 2 * B - 2 * B * schemes_curves_prop_lem_1272 ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [schemes_curves_prop_lem_1272, h, (coeff_ne_zero_of_val_lem σ h).le]
    · simp [schemes_curves_prop_lem_1272, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3548 (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_2208 two_ne_zero (by norm_num) (tendsto_eq_zero_lem_4 hν) hπ)
    hB.le
  nlinarith
private theorem convex_measure_le_lem_4220 (L : ConvexMeasureNs832 M hM) (L' : ConvexMeasureNs832 N hN) (val_fld_2606 : 0 < ϑ)
    (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ))
    (hz' : ∀ i, IsConvexMeasureEqPred84 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) ϑ (r * ϑ)) {ξ : FilteredRingGrading L.S} {val_fld_48 : FilteredRingGrading L'.S}
    (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) (h_step_hyp_30254 : L'.ConvexMeasureNs24 ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) val_fld_48) (s : K) :
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) (L'.artin_galois_eventually_lem_124 s val_fld_48) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := inj_le_lem_8 hM L val_fld_2606 hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := inj_le_lem_8 hN L' val_fld_2606 hν hπ hz' h_step_hyp_30254
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := val_fld_2606
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := core_arithmetic_eventually_of_abs_lem hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [convex_measure_eq_of_inj_lem_28 hM hN φ hφ val_fld_2606 hσ s] at a₂
  have det_eq_lem_342 := dist_triangle (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ))
    (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s)) (L'.artin_galois_eventually_lem_124 s val_fld_48)
  rw [convex_measure_eq_lem_2140, dist_comm (L.artin_galois_eventually_lem_124 s ξ)] at det_eq_lem_342
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine det_eq_lem_342.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (injDef_116 hM ν ϑ r z σ s) (L.artin_galois_eventually_lem_124 s ξ) -
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (injDef_116 hM ν ϑ r z σ s)) (L'.artin_galois_eventually_lem_124 s val_fld_48))]
end Compare
omit hM in
private theorem convex_measure_exists_lem_404 {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM) (val_fld_2606 : (0 : ℝ) < ϑ)
    (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, ConvexMeasureExactNs (z i) R) {ξ : FilteredRingGrading L.S} (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) :
    ∃ ζ, L.ConvexMeasureNs24 ν ϑ (fun i => (z i).convex_measure_prop_lem ϑ 0 val_fld_2606) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have h₂ := abelian_heights_le_lem_48 (tendsto_eq_zero_lem_4 hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν val_fld_2606 (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ val_fld_2606.le]) _
    fun i => (convex_measure_eq_lem_3364 val_fld_2606 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.IsSumZmodLePred8 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using FilteredRingGrading.convex_measure_le_lem_3330 val_fld_2606 (z i) (θ := 0)
theorem convex_measure_prop_lem_452 {N : ConvexMeasureNs826.{0} K} (hN : N.mass_2 = 1) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (L : ConvexMeasureNs832 M hM)
    (L' : ConvexMeasureNs832 N hN) (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, ConvexMeasureExactNs (z i) R) {ξ : FilteredRingGrading L.S}
    {val_fld_48 : FilteredRingGrading L'.S} (hξ : L.ConvexMeasureNs24 ν ϑ z ξ)
    (h_step_hyp_30254 : L'.ConvexMeasureNs24 ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) val_fld_48) (s : K) :
    dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) (L'.artin_galois_eventually_lem_124 s val_fld_48) ≤ 9 * √r * ϑ := by
  have h_step_hyp_13212 : (0 : ℝ) < ϑ := val_fld_2606
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) h_step_hyp_13212
  have hR' : R ≤ r * ϑ := by linarith
  have h_step_hyp_1008 : ∀ x : M.F, ConvexMeasureExactNs x R → ConvexMeasureExactNs (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.matrix_linear_eq_lem_13016,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.matrix_linear_eq_lem_9968⟩
  obtain ⟨ζ, hζ, h_step_hyp_41096⟩ := convex_measure_exists_lem_404 L h_step_hyp_13212 hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', h_step_hyp_26772⟩ := convex_measure_exists_lem_404 L' h_step_hyp_13212 hν hπ hR'
    (z := fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z i)) (fun i => h_step_hyp_1008 _ (hz i)) h_step_hyp_30254
  have c := convex_measure_le_lem_4220 hM hN φ hφ L L' val_fld_2606 hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => convex_measure_eq_lem_3364 h_step_hyp_13212 (hz i) hR')
    (fun i => convex_measure_eq_lem_3364 h_step_hyp_13212 (h_step_hyp_1008 _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ξ)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L.artin_galois_eventually_lem_124 s ζ))
    (L'.artin_galois_eventually_lem_124 s ζ') (L'.artin_galois_eventually_lem_124 s val_fld_48)
  rw [convex_measure_eq_lem_2140] at t
  have e₁ := (L.convex_measure_iff_lem_216 s ξ ζ).trans h_step_hyp_41096
  have e₂ := (L'.convex_measure_iff_lem_216 s ζ' val_fld_48).trans ((dist_comm ζ' val_fld_48).trans_le h_step_hyp_26772)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) h_step_hyp_13212.le
  linarith
end PlacedTensorLiouville.MatrixLinearNs370
