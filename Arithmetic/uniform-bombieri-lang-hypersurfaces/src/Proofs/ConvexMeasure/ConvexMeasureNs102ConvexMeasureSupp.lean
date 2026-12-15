import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs102

variable {n : ℕ}

private lemma convex_measure_prop_of_supp_lem_2 {Ω : Set (Space2 n)} {F : Space2 n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma cont_eq_of_supp_lem_2 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {F G : Space2 n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (h_step_hyp_61992.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem convex_measure_eq_lem_7600 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u θ : Space2 n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : IsSuppSubsetPred4 Ω θ) : IsSuppSubsetPred4 Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨convex_measure_prop_of_supp_lem_2 (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (h_step_hyp_61992.mem_nhds hy)).mul h1.contDiffAt

theorem convex_measure_eq_lem_896 {Ω : Set (Space2 n)} {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 Ω θ) :
    IsSuppSubsetPred4 Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem convex_measure_eq_of_diff_lem_26 {θ : Space2 n → ℂ} {y : Space2 n} (hθ : DifferentiableAt ℝ θ y) (v : Space2 n) :
    derivDef_8 (fun z => conj (θ z)) y v = conj (derivDef_32 θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [derivDef_8, derivDef_32, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma integrable_deriv_integral_eq_lem {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g θ : Space2 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : IsSuppSubsetPred4 Ω θ) (w : Space2 n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have matrix_linear_mem_lem_2216 : ContinuousOn g Ω := hg.continuousOn
  have matrix_linear_eq_lem_5466 : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen h_step_hyp_61992 le_rfl).clm_apply continuousOn_const)
  have h_le_hyp_10488 : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have core_arithmetic_le_lem_4728 : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (cont_eq_of_supp_lem_2 h_step_hyp_61992 matrix_linear_mem_lem_2216 h_le_hyp_10488 hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have core_arithmetic_le_lem_2850 : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (cont_eq_of_supp_lem_2 h_step_hyp_61992 matrix_linear_eq_lem_5466 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have core_arithmetic_le_lem_3670 : Integrable (fun y => g y * θ y) :=
    (cont_eq_of_supp_lem_2 h_step_hyp_61992 matrix_linear_mem_lem_2216 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable core_arithmetic_le_lem_2850 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_3670 ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (h_step_hyp_61992.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem integral_eq_lem_348 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g θ : Space2 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : IsSuppSubsetPred4 Ω θ) (v : Space2 n) :
    ∫ y, g y * derivDef_32 θ y v = -∫ y, derivDef_32 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 hg hθ v
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 hg hθ (I • v)
  have e1 : (fun y => g y * derivDef_32 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [derivDef_32]; ring
  have e2 : (fun y => derivDef_32 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [derivDef_32]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (mvpoly_poly_eq_lem_1986.const_mul _), integral_add (a2.const_mul _)
    (polynomial_rings_eq_lem_4406.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, polynomial_rings_eq_lem_3516]
  ring

theorem integral_eq_lem_336 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g θ : Space2 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : IsSuppSubsetPred4 Ω θ) (v : Space2 n) :
    ∫ y, g y * derivDef_8 θ y v = -∫ y, derivDef_8 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 hg hθ v
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 hg hθ (I • v)
  have e1 : (fun y => g y * derivDef_8 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [derivDef_8]; ring
  have e2 : (fun y => derivDef_8 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [derivDef_8]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (mvpoly_poly_eq_lem_1986.const_mul _), integral_add (a2.const_mul _)
    (polynomial_rings_eq_lem_4406.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, polynomial_rings_eq_lem_3516]
  ring

private lemma convex_measure_eq_lem_2996 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space2 n) : ContDiffOn ℝ ∞ (fun y => derivDef_32 g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen h_step_hyp_61992 (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [derivDef_32]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma convex_measure_eq_lem_7022 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : Space2 n} (hy : y ∈ Ω) (a c : Space2 n) :
    derivDef_32 (fun z => derivDef_32 g z c) y a = derivDef_32 (fun z => derivDef_32 g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (h_step_hyp_61992.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have h_diff_on_diff_hyp_6 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : Space2 n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply h_diff_on_diff_hyp_6 (differentiableAt_const u)]
    simp
  have hdu : ∀ u : Space2 n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => h_diff_on_diff_hyp_6.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : Space2 n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [derivDef_32]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem integral_eq_zero_lem_24 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g θ : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : IsSuppSubsetPred4 Ω θ) (j k : Fin n) :
    ∫ y, (derivDef_32 g y (convexMeasureDef_898 k) * derivDef_32 θ y (convexMeasureDef_898 j) - derivDef_32 g y (convexMeasureDef_898 j) * derivDef_32 θ y (convexMeasureDef_898 k)) = 0 := by
  have hk := convex_measure_eq_lem_2996 h_step_hyp_61992 hg (convexMeasureDef_898 k)
  have hj := convex_measure_eq_lem_2996 h_step_hyp_61992 hg (convexMeasureDef_898 j)
  have core_arithmetic_le_lem_4728 : Integrable (fun y => derivDef_32 g y (convexMeasureDef_898 k) * derivDef_32 θ y (convexMeasureDef_898 j)) := by
    obtain ⟨a1, -, -⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 (hk.of_le (by simp)) hθ (convexMeasureDef_898 j)
    obtain ⟨mvpoly_poly_eq_lem_1986, -, -⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 (hk.of_le (by simp)) hθ (I • convexMeasureDef_898 j)
    have : (fun y => derivDef_32 g y (convexMeasureDef_898 k) * derivDef_32 θ y (convexMeasureDef_898 j)) = fun y =>
        (1 / 2 : ℂ) * (derivDef_32 g y (convexMeasureDef_898 k) * fderiv ℝ θ y (convexMeasureDef_898 j)) +
          (I / 2) * (derivDef_32 g y (convexMeasureDef_898 k) * fderiv ℝ θ y (I • convexMeasureDef_898 j)) := by
      funext y; simp only [derivDef_32]; ring
    rw [this]; exact (a1.const_mul _).add (mvpoly_poly_eq_lem_1986.const_mul _)
  have core_arithmetic_le_lem_2850 : Integrable (fun y => derivDef_32 g y (convexMeasureDef_898 j) * derivDef_32 θ y (convexMeasureDef_898 k)) := by
    obtain ⟨a1, -, -⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 (hj.of_le (by simp)) hθ (convexMeasureDef_898 k)
    obtain ⟨mvpoly_poly_eq_lem_1986, -, -⟩ := integrable_deriv_integral_eq_lem h_step_hyp_61992 (hj.of_le (by simp)) hθ (I • convexMeasureDef_898 k)
    have : (fun y => derivDef_32 g y (convexMeasureDef_898 j) * derivDef_32 θ y (convexMeasureDef_898 k)) = fun y =>
        (1 / 2 : ℂ) * (derivDef_32 g y (convexMeasureDef_898 j) * fderiv ℝ θ y (convexMeasureDef_898 k)) +
          (I / 2) * (derivDef_32 g y (convexMeasureDef_898 j) * fderiv ℝ θ y (I • convexMeasureDef_898 k)) := by
      funext y; simp only [derivDef_32]; ring
    rw [this]; exact (a1.const_mul _).add (mvpoly_poly_eq_lem_1986.const_mul _)
  rw [integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, integral_eq_lem_348 h_step_hyp_61992 (hk.of_le (by simp)) hθ,
    integral_eq_lem_348 h_step_hyp_61992 (hj.of_le (by simp)) hθ]
  have : (fun y => derivDef_32 (fun z => derivDef_32 g z (convexMeasureDef_898 k)) y (convexMeasureDef_898 j) * θ y) =
      fun y => derivDef_32 (fun z => derivDef_32 g z (convexMeasureDef_898 j)) y (convexMeasureDef_898 k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [convex_measure_eq_lem_7022 h_step_hyp_61992 hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end Arithmetic2.Hyperbolic.ConvexMeasureNs102
