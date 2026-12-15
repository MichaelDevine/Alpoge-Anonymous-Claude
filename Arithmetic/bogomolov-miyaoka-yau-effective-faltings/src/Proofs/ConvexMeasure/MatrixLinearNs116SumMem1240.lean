import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRings960

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

section h_step_hyp_5514
variable {X ι : Type*} [Fintype ι] {τ : ι → X} {F : Set X}

theorem sum_mem_lem_1240 {M : Type*} [AddCommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∑ᶠ x ∈ F, g x = ∑ i, g (τ i) := by
  rw [← finsum_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem prod_mem_lem_366 {M : Type*} [CommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∏ᶠ x ∈ F, g x = ∏ i, g (τ i) := by
  rw [← finprod_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finprod_mem_univ,
    finprod_eq_prod_of_fintype]

theorem mvpoly_poly_sum_eq_zero_lem (h : BijOn τ univ F) (g : X → ℝ≥0∞) : ∑' x : F, g x = ∑ i, g (τ i) := by
  rw [← h.image_eq, tsum_image g h.injOn, tsum_univ (fun i => g (τ i)), tsum_fintype]

end h_step_hyp_5514

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem mvpoly_poly_exists_lem_96 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ξ : Space2 n} (h : MvPolynomial.eval ξ U.Δ = 0) : U.abs_le_lem_6 ξ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 ?_
  rw [show U.p x = ξ from hx.2, h]

theorem mvpoly_poly_ne_zero_lem_212 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ξ : Space2 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : Fin U.deg_ne_lem → Space2 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.IsDiffOnDiffMemPred (ball ξ r) (σ i)) ∧ ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.abs_le_lem_6 ζ) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (mvpoly_poly_abs_exists_lem_8 U.Δ) ξ hξ
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 (ball ξ r) isOpen_ball (convex_ball ξ r) hs
  exact ⟨r, hr, σ, hs, h1, h2⟩

theorem convex_measure_exists_of_mvpoly_poly_lem_4 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.IsDiffOnDiffMemPred O σ ∧ σ (U.p x) = x := by
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 O hO hc hΔ
  obtain ⟨i, -, hi⟩ := (h2 _ hp).surjOn (show x ∈ U.abs_le_lem_6 (U.p x) from ⟨hx, rfl⟩)
  exact ⟨σ i, h1 i, hi⟩

theorem convex_measure_exists_lem_188 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {x : X} (hx : x ∈ U.Ω) :
    ∃ r > (0 : ℝ), ∃ σ, U.IsDiffOnDiffMemPred (ball (U.p x) r) σ ∧ σ (U.p x) = x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (mvpoly_poly_abs_exists_lem_8 U.Δ) _ (hU.2.1 x hx)
  exact ⟨r, hr, convex_measure_exists_of_mvpoly_poly_lem_4 sh hU isOpen_ball (convex_ball _ r) hs hx (mem_ball_self hr)⟩

theorem convex_measure_eq_lem_2408 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O O' : Set (Space2 n)} {σ σ' : Space2 n → X}
    (h : U.IsDiffOnDiffMemPred O σ) (h' : U.IsDiffOnDiffMemPred O' σ') {ξ : Space2 n} (hξ : ξ ∈ O) (h_step_hyp_30254 : ξ ∈ O') (e : σ ξ = σ' ξ) :
    σ =ᶠ[𝓝 ξ] σ' := by
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  rw [e] at h1
  filter_upwards [(tendsto_prop_lem_10 h' h_step_hyp_30254).eventually h1, h'.1.mem_nhds h_step_hyp_30254] with ζ h2 h3
  rwa [(h'.2.2 ζ h3).2] at h2

theorem convex_measure_prop_lem_624 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} {σ σ' : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ)
    (h' : U.IsDiffOnDiffMemPred O σ') (hO : IsPreconnected O) {ξ : Space2 n} (hξ : ξ ∈ O) (e : σ ξ = σ' ξ) : EqOn σ σ' O := by
  have key : O ⊆ {ζ | σ =ᶠ[𝓝 ζ] σ'} := by
    refine hO.subset_left_of_subset_union (v := {ζ | ∀ᶠ η in 𝓝 ζ, σ η ≠ σ' η})
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds ?_ ?_
      ⟨ξ, hξ, convex_measure_eq_lem_2408 sh hU h h' hξ hξ e⟩
    · exact Set.disjoint_left.2 fun ζ h1 h2 => h2.self_of_nhds (Filter.EventuallyEq.eq_of_nhds h1)
    · intro ζ hζ
      by_cases hc : σ ζ = σ' ζ
      · exact Or.inl (convex_measure_eq_lem_2408 sh hU h h' hζ hζ hc)
      · right
        have hΔ : MvPolynomial.eval ζ U.Δ ≠ 0 := by
          have := hU.2.1 _ (h.2.2 ζ hζ).1
          rwa [(h.2.2 ζ hζ).2] at this
        obtain ⟨r, hr, τ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hΔ
        have hm := mem_ball_self (x := ζ) hr
        obtain ⟨i, -, hi⟩ := (h2 ζ hm).surjOn (show σ ζ ∈ U.abs_le_lem_6 ζ from h.2.2 ζ hζ)
        obtain ⟨j, -, hj⟩ := (h2 ζ hm).surjOn (show σ' ζ ∈ U.abs_le_lem_6 ζ from h'.2.2 ζ hζ)
        have hij : i ≠ j := fun hij => hc (by rw [← hi, ← hj, hij])
        filter_upwards [convex_measure_eq_lem_2408 sh hU (h1 i) h hm hζ hi, convex_measure_eq_lem_2408 sh hU (h1 j) h' hm hζ hj,
          ball_mem_nhds ζ hr] with η e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
        exact hij ((h2 η matrix_linear_eq_lem_9940).injOn (mem_univ i) (mem_univ j) (e1.trans (matrix_linear_eq_lem_662.trans e2.symm)))
  exact fun ζ hζ => Filter.EventuallyEq.eq_of_nhds (key hζ)

theorem convex_measure_eq_lem_6402 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} {σ : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ)
    {ξ : Space2 n} (hξ : ξ ∈ O) : map σ (𝓝 ξ) = 𝓝[U.Ω] (σ ξ) := by
  refine le_antisymm (tendsto_prop_lem_10 h hξ) ?_
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  have h2 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    have := (sh n X U hU).1 _ (h.2.2 ξ hξ).1
    rwa [ContinuousWithinAt, (h.2.2 ξ hξ).2] at this
  intro s hs
  filter_upwards [h1, h2 hs] with x e1 e2
  rwa [mem_preimage, mem_preimage, e1] at e2

theorem mvpoly_poly_cont_ne_zero_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun ξ => ∑ᶠ x ∈ U.abs_le_lem_6 ξ, φ x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
  have hm := mem_ball_self (x := ξ) hr
  have : ContinuousAt (fun ζ => ∑ i, φ (σ i ζ)) ξ :=
    tendsto_finsetSum _ fun i _ => (hφ _ ((h1 i).2.2 ξ hm).1).tendsto.comp (tendsto_prop_lem_10 (h1 i) hm)
  refine (this.congr ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using (sum_mem_lem_1240 (h2 ζ hζ) φ).symm

theorem mvpoly_poly_diff_on_ne_zero_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) :
    DifferentiableOn ℂ (fun ξ => ∏ᶠ x ∈ U.abs_le_lem_6 ξ, f x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
  have : DifferentiableAt ℂ (fun ζ => ∏ i, f (σ i ζ)) ξ :=
    (HasFDerivAt.finsetProd fun i _ =>
      ((hf _ _ (h1 i)).differentiableAt (ball_mem_nhds ξ hr)).hasFDerivAt).differentiableAt
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using prod_mem_lem_366 (h2 ζ hζ) f

theorem mvpoly_poly_ne_zero_of_norm_lem (sh : IsMvpolyPolyDerivNeZeroPred) (li : Liouville) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    {m : ℕ} {C : ℝ} (h : ∀ x ∈ U.Ω, ‖f x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ m) : ∃ Q : MvPolynomial (Fin n) ℂ,
      ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∏ᶠ x ∈ U.abs_le_lem_6 ξ, f x = MvPolynomial.eval ξ Q := by
  obtain ⟨Q, -, hQ⟩ := li n (2 * m * U.deg_ne_lem) U.Δ _ ((C ^ 2) ^ U.deg_ne_lem) hU.1 (mvpoly_poly_diff_on_ne_zero_lem sh hU hf) (by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
    have hm := mem_ball_self (x := ξ) hr
    rw [prod_mem_lem_366 (h2 ξ hm) f, norm_prod, ← Finset.prod_pow, pow_mul, ← mul_pow]
    calc ∏ i, ‖f (σ i ξ)‖ ^ 2 ≤ ∏ _i : Fin U.deg_ne_lem, C ^ 2 * (1 + matrixNormSumDef ξ) ^ (2 * m) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          have h3 := h _ ((h1 i).2.2 ξ hm).1
          rw [((h1 i).2.2 ξ hm).2] at h3
          rw [mul_comm 2 m, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by simp)
  exact ⟨Q, hQ⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
