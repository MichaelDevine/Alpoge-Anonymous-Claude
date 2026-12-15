import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2)

variable {X : Type} {n : ℕ}

private theorem core_arithmetic_eq_lem_25508 [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := by
  intro x _
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun y => (⟨y.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

private theorem matrix_linear_eq_lem_8074 [TopologicalSpace X] (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 :=
  ⟨core_arithmetic_eq_lem_25508 _, fun x _ => by simp⟩

private def submoduleDef_274 (c : Space2 n) (r : ℝ) (ξ : Space2 n) : ℝ := min 1 (max 0 (3 - 2 * dist ξ c / r))

private theorem cont_le_lem_24 (c : Space2 n) (r : ℝ) : Continuous (submoduleDef_274 c r) := by
  unfold submoduleDef_274; fun_prop

private theorem convex_measure_le_lem_1612 (c : Space2 n) (r : ℝ) (ξ : Space2 n) : 0 ≤ submoduleDef_274 c r ξ :=
  le_min zero_le_one (le_max_left _ _)

private theorem convex_measure_le_lem_3786 (c : Space2 n) (r : ℝ) (ξ : Space2 n) : submoduleDef_274 c r ξ ≤ 1 := min_le_left _ _

private theorem convex_measure_eq_zero_lem_334 {c ξ : Space2 n} {r : ℝ} (hr : 0 < r) (h : dist ξ c ≤ r) : submoduleDef_274 c r ξ = 1 := by
  have : 2 * dist ξ c / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem convex_measure_eq_zero_lem_1026 {c ξ : Space2 n} {r : ℝ} (hr : 0 < r) (h : 3 / 2 * r ≤ dist ξ c) :
    submoduleDef_274 c r ξ = 0 := by
  have : 3 ≤ 2 * dist ξ c / r := by rw [le_div_iff₀ hr]; linarith
  unfold submoduleDef_274
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

open Classical in
private def ArtinGaloisNs88.contDef_2 (T : ArtinGaloisNs88 X n) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  if x ∈ T.V.Ω ∧ T.ι (T.V.p x) = x then ENNReal.ofReal (submoduleDef_274 T.c T.r (T.V.p x) * F x) else 0

variable [TopologicalSpace X]

private theorem ArtinGaloisNs88.cont_prop_lem_32 (deriv_sum_eq_of_analytic_lem : IsMvpolyPolyDerivNeZeroPred) (val_fld_4658 : ConvexMeasureNs414) {U : MatrixLinearNs626 X n}
    {T : ArtinGaloisNs88 X n} (hT : T.ConvexMeasureNs1992 U) {F : X → ℝ} (hF : ContinuousOn F T.V.Ω) :
    ContinuousOn (T.contDef_2 F) T.V.Ω := by
  have h_eq_hyp_8672 := hT.1
  have hr : 0 < T.r := hT.2.1
  have h_exists_hyp_148 := hT.2.2
  have val_fld_5846 := deriv_sum_eq_of_analytic_lem n X T.V h_eq_hyp_8672.1
  have hpc : ContinuousOn T.V.p T.V.Ω := val_fld_5846.1
  have hloc := val_fld_5846.2.2.2.1
  have : T2Space T.V.Ω := (val_fld_4658 n X T.V h_eq_hyp_8672.1).1.1
  intro x hx
  have hpx : ContinuousWithinAt T.V.p T.V.Ω x := hpc x hx
  by_cases hb : T.V.p x ∈ ball T.c (2 * T.r)
  · have hdom : T.V.p x ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := ⟨hb, h_eq_hyp_8672.1.2.1 x hx⟩
    by_cases hι : T.ι (T.V.p x) = x
    · have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ι (T.V.p y) = y := by
        have := hloc T.matrix_linear_prop_of_mvpoly_poly_lem_2 T.ι h_exists_hyp_148 (T.V.p x) hdom
        rwa [hι] at this
      have hcont : ContinuousWithinAt (fun y => ENNReal.ofReal (submoduleDef_274 T.c T.r (T.V.p y) * F y)) T.V.Ω x :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((cont_le_lem_24 T.c T.r).continuousAt.comp_continuousWithinAt hpx).mul (hF x hx))
      refine hcont.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, self_mem_nhdsWithin] with y hy h_mem_hyp_2760
        simp [ArtinGaloisNs88.contDef_2, hy, h_mem_hyp_2760]
      · simp [ArtinGaloisNs88.contDef_2, hι, hx]
    · have hx' : T.ι (T.V.p x) ∈ T.V.Ω := (h_exists_hyp_148.2.2 _ hdom).1
      have hdisj : Disjoint (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        have coeff_ne_zero_of_val_lem : (⟨x, hx⟩ : T.V.Ω) ≠ ⟨T.ι (T.V.p x), hx'⟩ := fun h => hι (congrArg Subtype.val h).symm
        have := (Filter.disjoint_map Subtype.val_injective).2 (disjoint_nhds_nhds.2 coeff_ne_zero_of_val_lem)
        rwa [map_nhds_subtype_val, map_nhds_subtype_val] at this
      have h_mem_hyp_696 : T.matrix_linear_prop_of_mvpoly_poly_lem_2 ∈ 𝓝 (T.V.p x) := h_exists_hyp_148.1.mem_nhds hdom
      have htend : Tendsto (fun y => T.ι (T.V.p y)) (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((h_exists_hyp_148.2.1.continuousAt h_mem_hyp_696).tendsto).comp hpx
        · filter_upwards [hpx h_mem_hyp_696] with y hy
          exact (h_exists_hyp_148.2.2 _ hy).1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hdisj
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.contDef_2 F y = 0 := by
        filter_upwards [hA, htend hB] with y hyA h_mem_hyp_1420
        have coeff_ne_zero_of_val_lem : T.ι (T.V.p y) ≠ y := fun h => hAB.ne_of_mem hyA h_mem_hyp_1420 h.symm
        simp [ArtinGaloisNs88.contDef_2, coeff_ne_zero_of_val_lem]
      have h0 : T.contDef_2 F x = 0 := by simp [ArtinGaloisNs88.contDef_2, hι]
      exact continuousWithinAt_const.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12 h0
  · have hopen : IsOpen {ξ : Space2 n | 3 / 2 * T.r < dist ξ T.c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : T.V.p x ∈ {ξ : Space2 n | 3 / 2 * T.r < dist ξ T.c} := by
      simp only [mem_ball, not_lt] at hb
      show 3 / 2 * T.r < dist (T.V.p x) T.c
      linarith
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.contDef_2 F y = 0 := by
      filter_upwards [hpx (hopen.mem_nhds hmem)] with y hy
      simp [ArtinGaloisNs88.contDef_2, convex_measure_eq_zero_lem_1026 hr (le_of_lt hy)]
    have h0 : T.contDef_2 F x = 0 := by simp [ArtinGaloisNs88.contDef_2, convex_measure_eq_zero_lem_1026 hr (le_of_lt hmem)]
    exact continuousWithinAt_const.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12 h0

omit [TopologicalSpace X] in
private theorem ArtinGaloisNs88.integral_le_of_mvpoly_poly_lem {T : ArtinGaloisNs88 X n}
    (hΔ : ∀ x ∈ T.V.Ω, MvPolynomial.eval (T.V.p x) T.V.Δ ≠ 0) (hr : 0 < T.r) (F : X → ℝ) :
    T.V.mass_2 (T.contDef_2 F) ≤ ∫⁻ ζ in T.matrix_linear_prop_of_mvpoly_poly_lem_2, ENNReal.ofReal (F (T.ι ζ)) := by
  refine le_trans (lintegral_mono fun ξ => ?_) (lintegral_indicator_le _ _)
  have key : ∀ x : T.V.abs_le_lem_6 ξ, T.contDef_2 F x ≠ 0 →
      T.ι ξ = x.1 ∧ T.contDef_2 F x ≤ T.matrix_linear_prop_of_mvpoly_poly_lem_2.indicator (fun ζ => ENNReal.ofReal (F (T.ι ζ))) ξ := by
    intro x hx
    have h_mem_hyp_2324 : x.1 ∈ T.V.Ω := x.2.1
    have hpx : T.V.p x.1 = ξ := x.2.2
    unfold ArtinGaloisNs88.contDef_2 at hx ⊢
    split_ifs at hx ⊢ with hc
    · rw [hpx] at hc hx ⊢
      have h_eq_hyp_4572 : submoduleDef_274 T.c T.r ξ ≠ 0 := fun h => hx (by rw [h, zero_mul, ENNReal.ofReal_zero])
      have hlt : dist ξ T.c < 3 / 2 * T.r := by
        by_contra h
        exact h_eq_hyp_4572 (convex_measure_eq_zero_lem_1026 hr (not_lt.1 h))
      have hdom : ξ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := ⟨mem_ball.2 (by linarith), hpx ▸ hΔ x.1 h_mem_hyp_2324⟩
      refine ⟨hc.2, ?_⟩
      rw [indicator_of_mem hdom, hc.2, ENNReal.ofReal_mul (convex_measure_le_lem_1612 _ _ _)]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (convex_measure_le_lem_3786 _ _ _))
    · exact absurd rfl hx
  by_cases h : ∃ x : T.V.abs_le_lem_6 ξ, T.contDef_2 F x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'
      exact hx (Subtype.ext ((key x h').1.symm.trans (key x₀ hx₀).1))]
    exact (key x₀ hx₀).2
  · push Not at h
    simp [h]

private theorem ArtinGaloisNs88.convex_measure_lt_of_cont_norm_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} {T : ArtinGaloisNs88 X n} (hU : U.IsMatrixLinearEqPred1430)
    (hT : T.ConvexMeasureNs1992 U) {G : X → ℝ} (hG : ContinuousOn G U.Ω)
    (hfin : ∫⁻ ζ in T.matrix_linear_prop_of_mvpoly_poly_lem_2, ENNReal.ofReal (G (T.ι ζ) / ‖T.J (T.ι ζ)‖ ^ 2) < ⊤) :
    U.mass_2 (T.contDef_2 G) < ⊤ := by
  have h_eq_hyp_8672 := hT.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_hyp_61992, -⟩ := h_eq_hyp_8672.2.2.1
    rw [h_step_hyp_61992]
    exact fun x hx => hx.1
  have h_lt_hyp_1466 : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_eq_hyp_8672.2.2.2.2.2.1
  have h_mem_hyp_1720 : ContinuousOn T.J T.V.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X T.V h_eq_hyp_8672.1).2.2.2.2.2.1 T.J h_eq_hyp_8672.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => G x / ‖T.J x‖ ^ 2) T.V.Ω :=
    (hG.mono hVU).div (h_mem_hyp_1720.norm.pow 2) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 (h_lt_hyp_1466 x hx))
  have hcont := T.cont_prop_lem_32 witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem witt_subspace_eq_of_mvpoly_poly_lem_350.mass hT hF
  have key := ((witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U T.V T.J hU h_eq_hyp_8672).2.2.2 X id 1 (matrix_linear_eq_lem_8074 U)).2.2.2.1 _ hcont
  have heq : (fun x => ‖T.J (id x)‖ₑ ^ 2 * T.contDef_2 (fun x => G x / ‖T.J x‖ ^ 2) x) = T.contDef_2 G := by
    funext x
    unfold ArtinGaloisNs88.contDef_2
    split_ifs with h
    · have matrix_eq_zero_lem_168 := h_lt_hyp_1466 x h.1
      rw [id, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact mul_zero _
  calc U.mass_2 (T.contDef_2 G) = (U.pull id).mass_2 _ := by rw [← heq]; rfl
    _ = T.V.mass_2 (T.contDef_2 fun x => G x / ‖T.J x‖ ^ 2)    := key.symm
    _ ≤ _ := T.integral_le_of_mvpoly_poly_lem (fun x hx => h_eq_hyp_8672.1.2.1 x           hx) hT.2.1 _
    _ < ⊤ := hfin

private theorem convex_measure_prop_of_measurable_sum_lem_2 (val_fld_4658 : ConvexMeasureNs414) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    {g : X → ℝ≥0∞} {W : Set X} (hW : ∀ x ∈ W, W ∈ 𝓝[U.Ω] x) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ U.Ω, x ∉ W → g x = 0) : Measurable fun ξ => ∑' x : U.abs_le_lem_6 ξ, g x := by
  classical
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (val_fld_4658 n X U hU).1.2.2.2
  refine (hμ g ?_).1
  have hW' : IsOpen (Subtype.val ⁻¹' W : Set U.Ω) := isOpen_iff_mem_nhds.2 fun y hy => by
    have := hW y.1 hy
    rwa [← map_nhds_subtype_val] at this
  have : U.Ω.domRestrict g = (Subtype.val ⁻¹' W : Set U.Ω).piecewise (U.Ω.domRestrict g) 0 := by
    funext y
    by_cases hy : y.1 ∈ W
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, h0 y.1 y.2 hy]
  rw [this]
  exact ContinuousOn.measurable_piecewise (hg.comp continuous_subtype_val.continuousOn fun y hy => hy)
    continuousOn_const hW'.measurableSet

theorem convex_measure_eq_lem_6350 : IsConvexMeasureEqPred64 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 common n N X _ U T G hU hcov hG hfin
  have h_mem_hyp_1824 := hcov.1
  have hfinite : ∀ γ, U.mass_2 ((T γ).contDef_2 G) < ⊤ := fun γ =>
    (T γ).convex_measure_lt_of_cont_norm_lem witt_subspace_eq_of_mvpoly_poly_lem_350 hU (h_mem_hyp_1824 γ) hG (hfin γ)
  have h_step_hyp_2104 := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (h_mem_hyp_1824 γ).1
  have hmeas : ∀ γ, Measurable fun ξ => ∑' x : U.abs_le_lem_6 ξ, (T γ).contDef_2 G x := by
    intro γ
    have h_eq_hyp_8672 := (h_mem_hyp_1824 γ).1
    have hVU : (T γ).V.Ω ⊆ U.Ω := by
      obtain ⟨h, -, h_step_hyp_61992, -⟩ := h_eq_hyp_8672.2.2.1
      rw [h_step_hyp_61992]
      exact fun x hx => hx.1
    refine convex_measure_prop_of_measurable_sum_lem_2 witt_subspace_eq_of_mvpoly_poly_lem_350.mass hU.1 (h_step_hyp_2104.2.1 γ)
      ((T γ).cont_prop_lem_32 witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem witt_subspace_eq_of_mvpoly_poly_lem_350.mass (h_mem_hyp_1824 γ) (hG.mono hVU)) fun x _ hx => ?_
    simp [ArtinGaloisNs88.contDef_2, hx]
  have hae : ∀ᵐ ξ, ξ ∉ U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (T γ).V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_step_hyp_2104.1
  calc U.mass_2 (fun x => ENNReal.ofReal (G x))
      ≤ ∫⁻ ξ, ∑ γ, ∑' x : U.abs_le_lem_6 ξ, (T γ).contDef_2 G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [← Summable.tsum_finsetSum fun γ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hx : x.1 ∈ U.Ω := x.2.1
        have core_arithmetic_eq_lem_7230 : ∀ γ, x.1 ∈ (T γ).V.Ω := by
          intro γ
          by_contra h
          exact hξ ⟨x.1, ⟨hx, γ, h⟩, x.2.2⟩
        obtain ⟨γ, hball, hι⟩ := hcov.2 x.1 hx core_arithmetic_eq_lem_7230
        have hγ : (T γ).contDef_2 G x = ENNReal.ofReal (G x) := by
          simp only [ArtinGaloisNs88.contDef_2, core_arithmetic_eq_lem_7230 γ, hι, and_self, ite_true]
          rw [convex_measure_eq_zero_lem_334 (h_mem_hyp_1824 γ).2.1 (mem_ball.1 hball).le, one_mul]
        rw [← hγ]
        exact Finset.single_le_sum (f := fun γ => (T γ).contDef_2 G x) (fun _ _ => bot_le)
          (Finset.mem_univ γ)
    _ = ∑ γ, U.mass_2 ((T γ).contDef_2 G) := lintegral_finsetSum _ fun γ _ => hmeas γ
    _ < ⊤ := ENNReal.sum_lt_top.2 fun γ _ => hfinite γ

end Arithmetic2.MilnorWood.MatrixLinearNs110
