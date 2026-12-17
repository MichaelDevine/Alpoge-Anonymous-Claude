import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22)

variable {X : Type} {n : ℕ}

private theorem aux_lem_33088 [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := by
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

private theorem aux_lem_19057 [TopologicalSpace X] (U : aux_sym_2191 X n) : U.AuxNs151 id 1 :=
  ⟨aux_lem_33088 _, fun x _ => by simp⟩

private def aux_sym_8490 (c : AuxStruct22 n) (r : ℝ) (ξ : AuxStruct22 n) : ℝ := min 1 (max 0 (3 - 2 * dist ξ c / r))

private theorem continuous_lem_211 (c : AuxStruct22 n) (r : ℝ) : Continuous (aux_sym_8490 c r) := by
  unfold aux_sym_8490; fun_prop

private theorem aux_le_lem_3925 (c : AuxStruct22 n) (r : ℝ) (ξ : AuxStruct22 n) : 0 ≤ aux_sym_8490 c r ξ :=
  le_min zero_le_one (le_max_left _ _)

private theorem aux_le_lem_9207 (c : AuxStruct22 n) (r : ℝ) (ξ : AuxStruct22 n) : aux_sym_8490 c r ξ ≤ 1 := min_le_left _ _

private theorem aux_eq_lem_4839 {c ξ : AuxStruct22 n} {r : ℝ} (hr : 0 < r) (h : dist ξ c ≤ r) : aux_sym_8490 c r ξ = 1 := by
  have : 2 * dist ξ c / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem aux_eq_zero_lem_1953 {c ξ : AuxStruct22 n} {r : ℝ} (hr : 0 < r) (h : 3 / 2 * r ≤ dist ξ c) :
    aux_sym_8490 c r ξ = 0 := by
  have : 3 ≤ 2 * dist ξ c / r := by rw [le_div_iff₀ hr]; linarith
  unfold aux_sym_8490
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

open Classical in
private def AuxNs444.ennrealNnrealDef_2 (T : AuxNs444 X n) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  if x ∈ T.V.Ω ∧ T.ι (T.V.p x) = x then ENNReal.ofReal (aux_sym_8490 T.c T.r (T.V.p x) * F x) else 0

variable [TopologicalSpace X]

private theorem AuxNs444.continuous_lem_87 (aux_sym_8886 : mvpolyComplexDerivDef_4) (aux_sym_7687 : AuxNs1467) {U : aux_sym_2191 X n}
    {T : AuxNs444 X n} (hT : T.AuxNs6217 U) {F : X → ℝ} (hF : ContinuousOn F T.V.Ω) :
    ContinuousOn (T.ennrealNnrealDef_2 F) T.V.Ω := by
  have h_step_49534 := hT.1
  have hr : 0 < T.r := hT.2.1
  have h_step_16355 := hT.2.2
  have aux_sym_9614 := aux_sym_8886 n X T.V h_step_49534.1
  have hpc : ContinuousOn T.V.p T.V.Ω := aux_sym_9614.1
  have hloc := aux_sym_9614.2.2.2.1
  have : T2Space T.V.Ω := (aux_sym_7687 n X T.V h_step_49534.1).1.1
  intro x hx
  have hpx : ContinuousWithinAt T.V.p T.V.Ω x := hpc x hx
  by_cases hb : T.V.p x ∈ ball T.c (2 * T.r)
  · have hdom : T.V.p x ∈ T.aux_sym_94 := ⟨hb, h_step_49534.1.2.1 x hx⟩
    by_cases hι : T.ι (T.V.p x) = x
    · have aux_sym_398 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ι (T.V.p y) = y := by
        have := hloc T.aux_sym_94 T.ι h_step_16355 (T.V.p x) hdom
        rwa [hι] at this
      have hcont : ContinuousWithinAt (fun y => ENNReal.ofReal (aux_sym_8490 T.c T.r (T.V.p y) * F y)) T.V.Ω x :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((continuous_lem_211 T.c T.r).continuousAt.comp_continuousWithinAt hpx).mul (hF x hx))
      refine hcont.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [aux_sym_398, self_mem_nhdsWithin] with y hy h_step_35791
        simp [AuxNs444.ennrealNnrealDef_2, hy, h_step_35791]
      · simp [AuxNs444.ennrealNnrealDef_2, hι, hx]
    · have hx' : T.ι (T.V.p x) ∈ T.V.Ω := (h_step_16355.2.2 _ hdom).1
      have hdisj : Disjoint (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        have aux_sym_8036 : (⟨x, hx⟩ : T.V.Ω) ≠ ⟨T.ι (T.V.p x), hx'⟩ := fun h => hι (congrArg Subtype.val h).symm
        have := (Filter.disjoint_map Subtype.val_injective).2 (disjoint_nhds_nhds.2 aux_sym_8036)
        rwa [map_nhds_subtype_val, map_nhds_subtype_val] at this
      have h_step_8448 : T.aux_sym_94 ∈ 𝓝 (T.V.p x) := h_step_16355.1.mem_nhds hdom
      have htend : Tendsto (fun y => T.ι (T.V.p y)) (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((h_step_16355.2.1.continuousAt h_step_8448).tendsto).comp hpx
        · filter_upwards [hpx h_step_8448] with y hy
          exact (h_step_16355.2.2 _ hy).1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hdisj
      have aux_sym_398 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ennrealNnrealDef_2 F y = 0 := by
        filter_upwards [hA, htend hB] with y hyA h_step_17361
        have aux_sym_8036 : T.ι (T.V.p y) ≠ y := fun h => hAB.ne_of_mem hyA h_step_17361 h.symm
        simp [AuxNs444.ennrealNnrealDef_2, aux_sym_8036]
      have h0 : T.ennrealNnrealDef_2 F x = 0 := by simp [AuxNs444.ennrealNnrealDef_2, hι]
      exact continuousWithinAt_const.congr_of_eventuallyEq aux_sym_398 h0
  · have hopen : IsOpen {ξ : AuxStruct22 n | 3 / 2 * T.r < dist ξ T.c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : T.V.p x ∈ {ξ : AuxStruct22 n | 3 / 2 * T.r < dist ξ T.c} := by
      simp only [mem_ball, not_lt] at hb
      show 3 / 2 * T.r < dist (T.V.p x) T.c
      linarith
    have aux_sym_398 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ennrealNnrealDef_2 F y = 0 := by
      filter_upwards [hpx (hopen.mem_nhds hmem)] with y hy
      simp [AuxNs444.ennrealNnrealDef_2, aux_eq_zero_lem_1953 hr (le_of_lt hy)]
    have h0 : T.ennrealNnrealDef_2 F x = 0 := by simp [AuxNs444.ennrealNnrealDef_2, aux_eq_zero_lem_1953 hr (le_of_lt hmem)]
    exact continuousWithinAt_const.congr_of_eventuallyEq aux_sym_398 h0

omit [TopologicalSpace X] in
private theorem AuxNs444.integral_ennreal_le_of_mvpoly_lem {T : AuxNs444 X n}
    (hΔ : ∀ x ∈ T.V.Ω, MvPolynomial.eval (T.V.p x) T.V.Δ ≠ 0) (hr : 0 < T.r) (F : X → ℝ) :
    T.V.aux_sym_127 (T.ennrealNnrealDef_2 F) ≤ ∫⁻ ζ in T.aux_sym_94, ENNReal.ofReal (F (T.ι ζ)) := by
  refine le_trans (lintegral_mono fun ξ => ?_) (lintegral_indicator_le _ _)
  have key : ∀ x : T.V.aux_sym_124 ξ, T.ennrealNnrealDef_2 F x ≠ 0 →
      T.ι ξ = x.1 ∧ T.ennrealNnrealDef_2 F x ≤ T.aux_sym_94.indicator (fun ζ => ENNReal.ofReal (F (T.ι ζ))) ξ := by
    intro x hx
    have h_step_30220 : x.1 ∈ T.V.Ω := x.2.1
    have hpx : T.V.p x.1 = ξ := x.2.2
    unfold AuxNs444.ennrealNnrealDef_2 at hx ⊢
    split_ifs at hx ⊢ with hc
    · rw [hpx] at hc hx ⊢
      have h_step_26491 : aux_sym_8490 T.c T.r ξ ≠ 0 := fun h => hx (by rw [h, zero_mul, ENNReal.ofReal_zero])
      have hlt : dist ξ T.c < 3 / 2 * T.r := by
        by_contra h
        exact h_step_26491 (aux_eq_zero_lem_1953 hr (not_lt.1 h))
      have hdom : ξ ∈ T.aux_sym_94 := ⟨mem_ball.2 (by linarith), hpx ▸ hΔ x.1 h_step_30220⟩
      refine ⟨hc.2, ?_⟩
      rw [indicator_of_mem hdom, hc.2, ENNReal.ofReal_mul (aux_le_lem_3925 _ _ _)]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (aux_le_lem_9207 _ _ _))
    · exact absurd rfl hx
  by_cases h : ∃ x : T.V.aux_sym_124 ξ, T.ennrealNnrealDef_2 F x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'
      exact hx (Subtype.ext ((key x h').1.symm.trans (key x₀ hx₀).1))]
    exact (key x₀ hx₀).2
  · push Not at h
    simp [h]

private theorem AuxNs444.lt_of_integral_continuous_lem (aux_sym_8186 : AuxNs263) {U : aux_sym_2191 X n} {T : AuxNs444 X n} (hU : U.auxDef_10289)
    (hT : T.AuxNs6217 U) {G : X → ℝ} (hG : ContinuousOn G U.Ω)
    (hfin : ∫⁻ ζ in T.aux_sym_94, ENNReal.ofReal (G (T.ι ζ) / ‖T.J (T.ι ζ)‖ ^ 2) < ⊤) :
    U.aux_sym_127 (T.ennrealNnrealDef_2 G) < ⊤ := by
  have h_step_49534 := hT.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_54887, -⟩ := h_step_49534.2.2.1
    rw [h_step_54887]
    exact fun x hx => hx.1
  have h_step_35628 : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_step_49534.2.2.2.2.2.1
  have h_step_21458 : ContinuousOn T.J T.V.Ω := (aux_sym_8186.aux_sym_8886 n X T.V h_step_49534.1).2.2.2.2.2.1 T.J h_step_49534.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => G x / ‖T.J x‖ ^ 2) T.V.Ω :=
    (hG.mono hVU).div (h_step_21458.norm.pow 2) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 (h_step_35628 x hx))
  have hcont := T.continuous_lem_87 aux_sym_8186.aux_sym_8886 aux_sym_8186.mass hT hF
  have key := ((aux_sym_8186.change n X U T.V T.J hU h_step_49534).2.2.2 X id 1 (aux_lem_19057 U)).2.2.2.1 _ hcont
  have heq : (fun x => ‖T.J (id x)‖ₑ ^ 2 * T.ennrealNnrealDef_2 (fun x => G x / ‖T.J x‖ ^ 2) x) = T.ennrealNnrealDef_2 G := by
    funext x
    unfold AuxNs444.ennrealNnrealDef_2
    split_ifs with h
    · have aux_sym_5952 := h_step_35628 x h.1
      rw [id, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact mul_zero _
  calc U.aux_sym_127 (T.ennrealNnrealDef_2 G) = (U.pull id).aux_sym_127 _ := by rw [← heq]; rfl
    _ = T.V.aux_sym_127 (T.ennrealNnrealDef_2 fun x => G x / ‖T.J x‖ ^ 2)    := key.symm
    _ ≤ _ := T.integral_ennreal_le_of_mvpoly_lem (fun x hx => h_step_49534.1.2.1 x           hx) hT.2.1 _
    _ < ⊤ := hfin

private theorem measurable_sum_of_ennreal_lem (aux_sym_7687 : AuxNs1467) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9)
    {g : X → ℝ≥0∞} {W : Set X} (hW : ∀ x ∈ W, W ∈ 𝓝[U.Ω] x) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ U.Ω, x ∉ W → g x = 0) : Measurable fun ξ => ∑' x : U.aux_sym_124 ξ, g x := by
  classical
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (aux_sym_7687 n X U hU).1.2.2.2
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

theorem aux_lem_27643 : auxDef_3708 := by
  intro aux_sym_8186 common n N X _ U T G hU hcov hG hfin
  have h_step_23016 := hcov.1
  have hfinite : ∀ γ, U.aux_sym_127 ((T γ).ennrealNnrealDef_2 G) < ⊤ := fun γ =>
    (T γ).lt_of_integral_continuous_lem aux_sym_8186 hU (h_step_23016 γ) hG (hfin γ)
  have h_step_1821 := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (h_step_23016 γ).1
  have hmeas : ∀ γ, Measurable fun ξ => ∑' x : U.aux_sym_124 ξ, (T γ).ennrealNnrealDef_2 G x := by
    intro γ
    have h_step_49534 := (h_step_23016 γ).1
    have hVU : (T γ).V.Ω ⊆ U.Ω := by
      obtain ⟨h, -, h_step_54887, -⟩ := h_step_49534.2.2.1
      rw [h_step_54887]
      exact fun x hx => hx.1
    refine measurable_sum_of_ennreal_lem aux_sym_8186.mass hU.1 (h_step_1821.2.1 γ)
      ((T γ).continuous_lem_87 aux_sym_8186.aux_sym_8886 aux_sym_8186.mass (h_step_23016 γ) (hG.mono hVU)) fun x _ hx => ?_
    simp [AuxNs444.ennrealNnrealDef_2, hx]
  have hae : ∀ᵐ ξ, ξ ∉ U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (T γ).V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_step_1821.1
  calc U.aux_sym_127 (fun x => ENNReal.ofReal (G x))
      ≤ ∫⁻ ξ, ∑ γ, ∑' x : U.aux_sym_124 ξ, (T γ).ennrealNnrealDef_2 G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [← Summable.tsum_finsetSum fun γ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hx : x.1 ∈ U.Ω := x.2.1
        have aux_sym_3246 : ∀ γ, x.1 ∈ (T γ).V.Ω := by
          intro γ
          by_contra h
          exact hξ ⟨x.1, ⟨hx, γ, h⟩, x.2.2⟩
        obtain ⟨γ, hball, hι⟩ := hcov.2 x.1 hx aux_sym_3246
        have hγ : (T γ).ennrealNnrealDef_2 G x = ENNReal.ofReal (G x) := by
          simp only [AuxNs444.ennrealNnrealDef_2, aux_sym_3246 γ, hι, and_self, ite_true]
          rw [aux_eq_lem_4839 (h_step_23016 γ).2.1 (mem_ball.1 hball).le, one_mul]
        rw [← hγ]
        exact Finset.single_le_sum (f := fun γ => (T γ).ennrealNnrealDef_2 G x) (fun _ _ => bot_le)
          (Finset.mem_univ γ)
    _ = ∑ γ, U.aux_sym_127 ((T γ).ennrealNnrealDef_2 G) := lintegral_finsetSum _ fun γ _ => hmeas γ
    _ < ⊤ := ENNReal.sum_lt_top.2 fun γ _ => hfinite γ

end aux_sym_5167.aux_sym_7962.aux_sym_279
