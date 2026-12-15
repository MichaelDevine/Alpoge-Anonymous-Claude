import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs1172

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

omit [TopologicalSpace X] in
private theorem ncard_norm_sum_le_lem (f : X → ℂ) (x : X) : cont_measurable_norm_eq_lem (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
  simp [cont_measurable_norm_eq_lem, matrixNormSumDef]

omit [TopologicalSpace X] in
private theorem ncard_sum_le_lem_10 {S : Set X} (hS : S.Finite) {g : X → ℝ} {c : ℝ} (h : ∀ x ∈ S, g x ≤ c) :
    ∑ᶠ x ∈ S, g x ≤ S.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS, Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => h x (hS.mem_toFinset.1 hx)

omit [TopologicalSpace X] in
private theorem sum_le_lem_192 {S : Set X} (hS : S.Finite) {g : X → ℝ} (h : ∀ x, 0 ≤ g x) {x : X} (hx : x ∈ S) :
    g x ≤ ∑ᶠ x ∈ S, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS]
  exact Finset.single_le_sum (fun y _ => h y) (hS.mem_toFinset.2 hx)

private theorem mvpoly_poly_norm_eventually_lem_4 {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) : max 1 (t / r) * r ≤ 1 + t := by
  rw [max_mul_of_nonneg _ _ hr.le, div_mul_cancel₀ _ hr.ne', one_mul]
  exact max_le (by linarith) (by linarith)

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_96 (sh : IsMvpolyPolyDerivNeZeroPred) (be : IsMvpolyPolyNormNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {m : ℕ} {f : X → ℂ}
    (hf : f ∈ U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α)) {ξ : Space2 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) {C : ℝ}
    (h : ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.abs_le_lem_6 ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ (m + 1)) : f = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and ((mvpoly_poly_abs_exists_lem_8 U.Δ).mem_nhds hξ))
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hf.2.1 x hx
  set t := ‖U.p x - ξ‖ with ht
  set K := (U.deg_ne_lem : ℝ) * C ^ 2 * (1 + t) ^ (2 * m) with hK
  have key : ∀ r, 0 < r → r < r₀ → r ≤ 1 → ‖f x‖ ^ 2 ≤ K * r ^ 2 := by
    intro r hr hr₁ hr₂
    have hb := be n X U Unit (fun _ => f) m ξ r (U.deg_ne_lem * (C ^ 2 * r ^ (2 * m + 2))) hU (fun _ => hf) hr
      (fun ζ hζ => by
        obtain ⟨h₁, h₂⟩ := hball ζ (closedBall_subset_ball hr₁ hζ)
        refine ⟨h₂, ?_⟩
        rw [← (sh n X U hU).2.1 ζ h₂]
        refine ncard_sum_le_lem_10 (hU.2.2.2 ζ) fun y hy => ?_
        rw [ncard_norm_sum_le_lem]
        have h₃ : ‖ζ - ξ‖ ≤ r := mem_closedBall_iff_norm.1 hζ
        calc ‖f y‖ ^ 2 ≤ (|C| * r ^ (m + 1)) ^ 2 := by
              gcongr
              exact (h₁ y hy).trans (by gcongr; exact le_abs_self C)
          _ = C ^ 2 * r ^ (2 * m + 2) := by rw [mul_pow, sq_abs]; ring) (U.p x)
    have h₁ := sum_le_lem_192 (hU.2.2.2 (U.p x)) (g := cont_measurable_norm_eq_lem fun _ : Unit => f) (fun y => polynomial_rings_le_lem_1180 _)
      (x := x) ⟨hx, rfl⟩
    rw [ncard_norm_sum_le_lem] at h₁
    calc ‖f x‖ ^ 2 ≤ _ := h₁.trans hb
      _ = U.deg_ne_lem * C ^ 2 * (max 1 (t / r) * r) ^ (2 * m) * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := by
        have := mvpoly_poly_norm_eventually_lem_4 hr hr₂ (norm_nonneg (U.p x - ξ))
        rw [hK]
        gcongr
  have lim : Tendsto (fun r : ℝ => K * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => K * r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₀ : ‖f x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
    exact key r hr.1 (hr.2.trans_le (min_le_left _ _)) (hr.2.le.trans (min_le_right _ _))
  simpa using le_antisymm h₀ (sq_nonneg _)

theorem submodule_le_lem_50 (sh : IsMvpolyPolyDerivNeZeroPred) (matrix_eq_lem_2602 : ConvexMeasureNs414) (be : IsMvpolyPolyNormNeZeroPred) (matrix_linear_eq_lem_534 : IsMvpolyPolySubmoduleEventuallyPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (m : ℕ) :
    Module.Finite ℂ (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α))) ∧
      dim (U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α)) ≤ U.deg_ne_lem * (m + n).choose n := by
  obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hU.1
  have hA : ∀ f ∈ Submodule.span ℂ (U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α)), f ∈ U.core_arithmetic_eq_lem_244 ((m : ℝ) • U.α) := fun f hf => by
    rw [← (matrix_eq_lem_2602 n X U hU).2.2.1]
    exact hf
  obtain ⟨l, hl⟩ := matrix_linear_eq_lem_534 n (m + 1) X U _ ξ hU hξ fun f hf => (hA f hf).1
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨C, hC⟩ := hl f hf
    exact Subtype.ext (matrix_linear_eq_zero_of_mvpoly_poly_lem_96 sh be hU (hA f.1 f.2) hξ hC)
  refine ⟨Module.Finite.of_injective l inj, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fin_fun, show m + 1 + n - 1 = m + n by omega] at this

end MatrixLinearNs1172

end Arithmetic2.MilnorWood.MatrixLinearNs116
