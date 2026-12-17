import Proofs.General.AuxLemmas772

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private lemma aux_lem_20874 {X : Type} (C : aux_sym_2191 X 1) : IsClosed (aux_decl_388 C) := by
  have h : Continuous fun t : ℂ => MvPolynomial.eval (aux_sym_283 t) C.Δ :=
    (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
  exact isClosed_eq h continuous_const

private lemma continuous_of_complex_lem_26 {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hw : ContDiffOn ℝ 2 w s) :
    ContinuousOn (aux_sym_2369 w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  unfold aux_sym_2369
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma of_complex_option_lem_12 {X ι : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {β : ι → Option ℂ}
    {e : ι → ℕ} {σ : ι → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hC : C.mvpolyComplexContinuousDef β e σ r₀)
    (hb : ∀ c, b = some c → c ∈ aux_decl_388 C) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) : aux_decl_240 b r θ ∉ aux_decl_388 C := by
  intro h
  obtain ⟨hr₀, hsep, -, -⟩ := hC
  obtain ⟨h1, h2⟩ := hsep (aux_decl_240 b r θ) h
  cases b with
  | none =>
    have hn : ‖aux_decl_240 none r θ‖ = r⁻¹ := by
      simp [aux_decl_240, norm_circleMap_zero, abs_of_pos hr]
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr'
    rw [hn] at h1
    linarith
  | some c =>
    have hc : MvPolynomial.eval (fun _ => c) C.Δ = 0 := hb c rfl
    have hn : ‖c - aux_decl_240 (some c) r θ‖ = r := by
      show ‖c - circleMap c r θ‖ = r
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have aux_sym_8036 : c ≠ aux_decl_240 (some c) r θ := by
      intro aux_sym_446
      have h0 : ‖c - aux_decl_240 (some c) r θ‖ = 0 := by rw [sub_eq_zero.2 aux_sym_446, norm_zero]
      linarith
    have := h2 c hc aux_sym_8036
    rw [hn] at this
    linarith

private lemma aux_mem_lem_1326 {e : ℕ} {r r₀ : ℝ} (he : 0 < e) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) :
    circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ ∈ complexNormDef_42 e r₀ := by
  have hρ : 0 < r ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  have hn : ‖circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ‖ = r ^ ((e : ℝ)⁻¹) := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    exact hρ.ne' hn.symm
  · rw [hn, Real.rpow_inv_natCast_pow hr.le he.ne']
    exact hr'

private lemma of_complex_option_lem_3 (β : Option ℂ) (e : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 fun θ => complexOptionDef_17 β e (circleMap 0 ρ θ) := by
  cases β with
  | none =>
    simp only [complexOptionDef_17, Option.elim]
    refine ((contDiff_circleMap 0 ρ).pow e).inv fun θ => pow_ne_zero _ ?_
    intro h0
    have hn := norm_circleMap_zero ρ θ
    rw [h0, norm_zero] at hn
    exact hρ (abs_eq_zero.1 hn.symm)
  | some c =>
    simp only [complexOptionDef_17, Option.elim]
    exact contDiff_const.add ((contDiff_circleMap 0 ρ).pow e)

private lemma of_complex_option_lem_10 (b : Option ℂ) {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ 1 (aux_decl_240 b r) := by
  cases b with
  | none =>
    have : aux_decl_240 none r = fun θ => (circleMap 0 r θ)⁻¹ := rfl
    rw [this]
    refine (contDiff_circleMap 0 r).inv fun θ h0 => ?_
    have hn := norm_circleMap_zero r θ
    rw [h0, norm_zero] at hn
    exact hr (abs_eq_zero.1 hn.symm)
  | some c => exact contDiff_circleMap c r

private lemma tendsto_nhds_lem_25 {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℝ => r ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have aux_sym_7719 : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 (e : ℝ)⁻¹ (Or.inr aux_sym_7719.le)).tendsto
    rw [Real.zero_rpow aux_sym_7719.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma sum_le_lem_171 {X : Type} {F : Set X} (hF : F.Finite) {μ : X → ℝ}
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

private lemma sum_eq_of_complex_lem_10 {X : Type} {F : Set X} (hF : F.Finite) (a : X → ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∑ᶠ x ∈ F, a x) v = ∑ᶠ x ∈ F, a x v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    FunLike.coe_sum, Finset.sum_apply]

private lemma integral_le_of_measure_lem_2 {f g : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : IntervalIntegrable g volume 0 l)
    (hle : ∀ θ ∈ Icc 0 l, f θ ≤ g θ) (hg0 : ∀ θ ∈ Icc 0 l, 0 ≤ g θ) :
    ∫ θ in (0 : ℝ)..l, f θ ≤ ∫ θ in (0 : ℝ)..l, g θ := by
  by_cases hf : IntervalIntegrable f volume 0 l
  · exact intervalIntegral.integral_mono_on hl hf hg hle
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hl hg0

theorem aux_lem_18552 : auxDef_11474 := by
  intro aux_sym_8186 aux_sym_9677 aux_sym_2420 aux_sym_8183 X Z G T _ _ _ _ _ C π c w μ a u k β e σ r₀ m b hC hπ hconn
    h_step_13132 h_step_47203 hb
  obtain ⟨ha, hμ, hμ0, hW, -, h_step_51591⟩ := aux_sym_9677 X Z G T C π c w μ a u hC hπ hconn
  have h_step_16355 := (aux_sym_8186.aux_sym_8886 1 X C hC).2.1
  have aux_sym_398 := Filter.eventually_all.2 fun i =>
    (tendsto_nhds_lem_25 (h_step_13132.2.2.1 i).1).eventually (h_step_47203 i)
  filter_upwards [aux_sym_398, Ioo_mem_nhdsGT h_step_13132.1] with r h_step_20835 hr
  have hI : ∀ i ∈ Finset.univ.filter (fun i => β i = b),
      |(∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
          (deriv (fun θ => complexOptionDef_17 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ)) - m i| ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
          ‖deriv (fun θ => complexOptionDef_17 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    intro i hi
    have hβ : β i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨he, -, hcont, hσ⟩ := h_step_13132.2.2.1 i
    have hρ : 0 < r ^ ((e i : ℝ)⁻¹) := Real.rpow_pos_of_pos hr.1 _
    have hmem := aux_mem_lem_1326 he hr.1 hr.2
    refine aux_sym_2420 X Z G T C π c w μ a u (fun θ => σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
      (fun θ => complexOptionDef_17 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) (2 * Real.pi) (m i) hC hπ hconn
      Real.two_pi_pos ?_ (of_complex_option_lem_3 b (e i) hρ.ne') ?_ ?_ (h_step_20835 i)
    · exact (hcont.comp_continuous (continuous_circleMap 0 _) hmem).continuousOn
    · intro θ _
      obtain ⟨h1, h2⟩ := hσ _ (hmem θ)
      exact ⟨h1, hβ ▸ h2⟩
    · have h := periodic_circleMap 0 (r ^ ((e i : ℝ)⁻¹)) 0
      rw [zero_add] at h
      simp only [h]
  have aux_sym_2568 : aux_decl_543 (fun t v => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x v) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
        (deriv (fun θ => complexOptionDef_17 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ) := by
    refine aux_sym_8183 X C k β e σ r₀ r (fun x => ⇑(a x)) b h_step_13132 hr.1 hr.2 hb ?_ ?_
    · exact (ha.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    · intro x v l _
      exact (a x).map_smul l v
  have aux_sym_4641 : aux_decl_543 (fun t v => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), √(μ x) * ‖v‖) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
        ‖deriv (fun θ => complexOptionDef_17 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    refine aux_sym_8183 X C k β e σ r₀ r (fun x v => √(μ x) * ‖v‖) b h_step_13132 hr.1 hr.2 hb ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn (hμ.comp continuousOn_fst fun p hp => hp.1)).mul
        (continuous_norm.comp continuous_snd).continuousOn
    · intro x v l hl
      simp only [norm_smul, Real.norm_of_nonneg hl]
      ring
  have hA : aux_decl_543 (fun t => ⇑(∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x)) b r =
      aux_decl_543 (fun t v => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x v) b r := by
    unfold aux_decl_543
    congr 1
    funext θ
    exact sum_eq_of_complex_lem_10 (hC.2.2.2 _) a _
  have hB : aux_decl_543 (fun t v => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), √(μ x) * ‖v‖) b r ≤
      C.aux_sym_377 * aux_decl_543 (fun t v => √(aux_sym_2369 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), w x) t) * ‖v‖) b r := by
    have h_step_16388 := continuous_of_complex_lem_26 (aux_lem_20874 C).isOpen_compl hW
    have h_step_7790 := of_complex_option_lem_10 b hr.1.ne'
    have hnot := of_complex_option_lem_12 h_step_13132 hb hr.1 hr.2
    unfold aux_decl_543
    rw [← intervalIntegral.integral_const_mul]
    refine integral_le_of_measure_lem_2 Real.two_pi_pos.le ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((Real.continuous_sqrt.comp (h_step_16388.comp_continuous h_step_7790.continuous hnot)).mul
        (h_step_7790.continuous_deriv le_rfl).norm)
    · intro θ _
      have ht := hnot θ
      dsimp only
      rw [(h_step_51591 _ ht).1, ← h_step_16355 (aux_sym_283 (aux_decl_240 b r θ)) ht]
      exact sum_le_lem_171 (hC.2.2.2 _) (fun x hx => hμ0 x hx.1) (norm_nonneg _)
    · intro θ _
      positivity
  rw [hA, aux_sym_2568, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hI).trans ?_)
  rw [← aux_sym_4641]
  exact hB

end aux_sym_5167.aux_sym_7962.Order
