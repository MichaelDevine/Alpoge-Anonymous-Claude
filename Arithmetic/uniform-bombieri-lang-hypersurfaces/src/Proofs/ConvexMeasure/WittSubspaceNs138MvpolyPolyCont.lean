import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open Arithmetic2.MilnorWood.Order

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2 matrixNormSumDef)

private lemma mvpoly_poly_cont_eq_lem_16 {X : Type} (C : MatrixLinearNs626 X 1) : IsClosed (InjMvpolyPolyStruct C) := by
  have h : Continuous fun t : ℂ => MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ :=
    (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
  exact isClosed_eq h continuous_const

private lemma cont_prop_lem_54 {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hw : ContDiffOn ℝ 2 w s) :
    ContinuousOn (derivDef_38 w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  unfold derivDef_38
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma convex_measure_prop_lem_1308 {X ι : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {β : ι → Option ℂ}
    {e : ι → ℕ} {σ : ι → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hC : C.IsConvexMeasurePropPred2 β e σ r₀)
    (hb : ∀ c, b = some c → c ∈ InjMvpolyPolyStruct C) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) : convexMeasureDef_32 b r θ ∉ InjMvpolyPolyStruct C := by
  intro h
  obtain ⟨hr₀, hsep, -, -⟩ := hC
  obtain ⟨h1, h2⟩ := hsep (convexMeasureDef_32 b r θ) h
  cases b with
  | none =>
    have hn : ‖convexMeasureDef_32 none r θ‖ = r⁻¹ := by
      simp [convexMeasureDef_32, norm_circleMap_zero, abs_of_pos hr]
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr'
    rw [hn] at h1
    linarith
  | some c =>
    have hc : MvPolynomial.eval (fun _ => c) C.Δ = 0 := hb c rfl
    have hn : ‖c - convexMeasureDef_32 (some c) r θ‖ = r := by
      show ‖c - circleMap c r θ‖ = r
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have coeff_ne_zero_of_val_lem : c ≠ convexMeasureDef_32 (some c) r θ := by
      intro polynomial_rings_eq_lem_148
      have h0 : ‖c - convexMeasureDef_32 (some c) r θ‖ = 0 := by rw [sub_eq_zero.2 polynomial_rings_eq_lem_148, norm_zero]
      linarith
    have := h2 c hc coeff_ne_zero_of_val_lem
    rw [hn] at this
    linarith

private lemma convex_measure_mem_lem_270 {e : ℕ} {r r₀ : ℝ} (he : 0 < e) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) :
    circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ ∈ IsNormAbsNeZeroPred2 e r₀ := by
  have hρ : 0 < r ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  have hn : ‖circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ‖ = r ^ ((e : ℝ)⁻¹) := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    exact hρ.ne' hn.symm
  · rw [hn, Real.rpow_inv_natCast_pow hr.le he.ne']
    exact hr'

private lemma convex_measure_eq_lem_2196 (β : Option ℂ) (e : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 fun θ => convexMeasureDef_864 β e (circleMap 0 ρ θ) := by
  cases β with
  | none =>
    simp only [convexMeasureDef_864, Option.elim]
    refine ((contDiff_circleMap 0 ρ).pow e).inv fun θ => pow_ne_zero _ ?_
    intro h0
    have hn := norm_circleMap_zero ρ θ
    rw [h0, norm_zero] at hn
    exact hρ (abs_eq_zero.1 hn.symm)
  | some c =>
    simp only [convexMeasureDef_864, Option.elim]
    exact contDiff_const.add ((contDiff_circleMap 0 ρ).pow e)

private lemma abs_eq_lem_1038 (b : Option ℂ) {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ 1 (convexMeasureDef_32 b r) := by
  cases b with
  | none =>
    have : convexMeasureDef_32 none r = fun θ => (circleMap 0 r θ)⁻¹ := rfl
    rw [this]
    refine (contDiff_circleMap 0 r).inv fun θ h0 => ?_
    have hn := norm_circleMap_zero r θ
    rw [h0, norm_zero] at hn
    exact hr (abs_eq_zero.1 hn.symm)
  | some c => exact contDiff_circleMap c r

private lemma tendsto_eq_lem_30 {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℝ => r ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 (e : ℝ)⁻¹ (Or.inr matrix_linear_eq_zero_lem_1192.le)).tendsto
    rw [Real.zero_rpow matrix_linear_eq_zero_lem_1192.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma ncard_sum_le_lem_4 {X : Type} {F : Set X} (hF : F.Finite) {μ : X → ℝ}
    (hμ : ∀ x ∈ F, 0 ≤ μ x) {c : ℝ} (hc : 0 ≤ c) :
    ∑ᶠ x ∈ F, √(μ x) * c ≤ F.ncard * (√(∑ᶠ x ∈ F, μ x) * c) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    Set.ncard_eq_toFinset_card F hF]
  have key : ∀ x ∈ hF.toFinset, √(μ x) * c ≤ √(∑ y ∈ hF.toFinset, μ y) * c := by
    intro x hx
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hc
    exact Finset.single_le_sum (fun y hy => hμ y ((Set.Finite.mem_toFinset hF).1 hy)) hx
  calc ∑ x ∈ hF.toFinset, √(μ x) * c ≤ ∑ _x ∈ hF.toFinset, √(∑ y ∈ hF.toFinset, μ y) * c :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_mem_lem_288 {X : Type} {F : Set X} (hF : F.Finite) (a : X → ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∑ᶠ x ∈ F, a x) v = ∑ᶠ x ∈ F, a x v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    FunLike.coe_sum, Finset.sum_apply]

private lemma integral_le_of_integrable_lem_10 {f g : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : IntervalIntegrable g volume 0 l)
    (hle : ∀ θ ∈ Icc 0 l, f θ ≤ g θ) (hg0 : ∀ θ ∈ Icc 0 l, 0 ≤ g θ) :
    ∫ θ in (0 : ℝ)..l, f θ ≤ ∫ θ in (0 : ℝ)..l, g θ := by
  by_cases hf : IntervalIntegrable f volume 0 l
  · exact intervalIntegral.integral_mono_on hl hf hg hle
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hl hg0

theorem convex_measure_eq_lem_6790 : IsCoreArithmeticEqPred2150 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_5900 val_fld_4992 val_fld_3272 X Z G T _ _ _ _ _ C π c w μ a u k β e σ r₀ m b hC hπ hconn
    h_mem_hyp_1056 h_step_hyp_53306 hb
  obtain ⟨ha, hμ, hμ0, hW, -, h_deriv_sum_hyp_4⟩ := val_fld_5900 X Z G T C π c w μ a u hC hπ hconn
  have h_exists_hyp_148 := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem 1 X C hC).2.1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := Filter.eventually_all.2 fun i =>
    (tendsto_eq_lem_30 (h_mem_hyp_1056.2.2.1 i).1).eventually (h_step_hyp_53306 i)
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, Ioo_mem_nhdsGT h_mem_hyp_1056.1] with r h_step_hyp_23518 hr
  have hI : ∀ i ∈ Finset.univ.filter (fun i => β i = b),
      |(∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
          (deriv (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ)) - m i| ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
          ‖deriv (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    intro i hi
    have hβ : β i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨he, -, hcont, hσ⟩ := h_mem_hyp_1056.2.2.1 i
    have hρ : 0 < r ^ ((e i : ℝ)⁻¹) := Real.rpow_pos_of_pos hr.1 _
    have hmem := convex_measure_mem_lem_270 he hr.1 hr.2
    refine val_fld_3272 X Z G T C π c w μ a u (fun θ => σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
      (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) (2 * Real.pi) (m i) hC hπ hconn
      Real.two_pi_pos ?_ (convex_measure_eq_lem_2196 b (e i) hρ.ne') ?_ ?_ (h_step_hyp_23518 i)
    · exact hcont.comp_continuous (continuous_circleMap 0 _) hmem
    · intro θ
      obtain ⟨h1, h2⟩ := hσ _ (hmem θ)
      exact ⟨h1, hβ ▸ h2⟩
    · exact (periodic_circleMap 0 (r ^ ((e i : ℝ)⁻¹))).comp (σ i)
  have val_fld_1424 : core_arithmetic_prop_lem_648 (fun t v => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x v) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
        (deriv (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ) := by
    refine val_fld_4992 X C k β e σ r₀ r (fun x => ⇑(a x)) b h_mem_hyp_1056 hr.1 hr.2 hb ?_ ?_
    · exact (ha.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    · intro x v l _
      exact (a x).map_smul l v
  have val_fld_2760 : core_arithmetic_prop_lem_648 (fun t v => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), √(μ x) * ‖v‖) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
        ‖deriv (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    refine val_fld_4992 X C k β e σ r₀ r (fun x v => √(μ x) * ‖v‖) b h_mem_hyp_1056 hr.1 hr.2 hb ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn (hμ.comp continuousOn_fst fun p hp => hp.1)).mul
        (continuous_norm.comp continuous_snd).continuousOn
    · intro x v l hl
      simp only [norm_smul, Real.norm_of_nonneg hl]
      ring
  have hA : core_arithmetic_prop_lem_648 (fun t => ⇑(∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x)) b r =
      core_arithmetic_prop_lem_648 (fun t v => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x v) b r := by
    unfold core_arithmetic_prop_lem_648
    congr 1
    funext θ
    exact sum_mem_lem_288 (hC.2.2.2 _) a _
  have hB : core_arithmetic_prop_lem_648 (fun t v => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), √(μ x) * ‖v‖) b r ≤
      C.deg_ne_lem * core_arithmetic_prop_lem_648 (fun t v => √(derivDef_38 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), w x) t) * ‖v‖) b r := by
    have h_cont_hyp_88 := cont_prop_lem_54 (mvpoly_poly_cont_eq_lem_16 C).isOpen_compl hW
    have h_eq_hyp_1346 := abs_eq_lem_1038 b hr.1.ne'
    have hnot := convex_measure_prop_lem_1308 h_mem_hyp_1056 hb hr.1 hr.2
    unfold core_arithmetic_prop_lem_648
    rw [← intervalIntegral.integral_const_mul]
    refine integral_le_of_integrable_lem_10 Real.two_pi_pos.le ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((Real.continuous_sqrt.comp (h_cont_hyp_88.comp_continuous h_eq_hyp_1346.continuous hnot)).mul
        (h_eq_hyp_1346.continuous_deriv le_rfl).norm)
    · intro θ _
      have ht := hnot θ
      dsimp only
      rw [(h_deriv_sum_hyp_4 _ ht).1, ← h_exists_hyp_148 (IsConvexMeasureExistsPred2 (convexMeasureDef_32 b r θ)) ht]
      exact ncard_sum_le_lem_4 (hC.2.2.2 _) (fun x hx => hμ0 x hx.1) (norm_nonneg _)
    · intro θ _
      positivity
  rw [hA, val_fld_1424, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hI).trans ?_)
  rw [← val_fld_2760]
  exact hB

end Arithmetic2.MilnorWood.WittSubspaceNs138
