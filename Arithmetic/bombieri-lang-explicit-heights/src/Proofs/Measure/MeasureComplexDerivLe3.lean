import Mathlib
import Proofs.Measure.MeasureComplexDerivMem
import Proofs.Measure.MeasureIntegrableIntegralMem2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped BoundedContinuousFunction

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2591.AuxNs443

theorem complex_deriv_le_of_dist_lem {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    {r b : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall z r))
    (hb : ∀ w ∈ closedBall z r, ‖f w‖ ≤ b) : ‖fderiv ℂ f z‖ ≤ b / r := by
  have aux_sym_989 : 0 ≤ b := (norm_nonneg _).trans (hb z (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg aux_sym_989 hr.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | aux_sym_6589
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 aux_sym_6589
  set ρ := r / ‖v‖ with hρ
  have h_step_22640 : 0 < ρ := div_pos hr hv'
  have hmaps : MapsTo (fun t : ℂ => z + t • v) (closedBall 0 ρ) (closedBall z r) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_closedBall, dist_zero_right] at ht
    calc ‖t‖ * ‖v‖ ≤ ρ * ‖v‖ := by gcongr
      _ = r := by rw [hρ]; field_simp
  have hgd : DifferentiableOn ℂ (fun t : ℂ => f (z + t • v)) (closure (ball 0 ρ)) := by
    rw [closure_ball _ h_step_22640.ne']
    exact hf.comp (by fun_prop : Differentiable ℂ fun t : ℂ => z + t • v).differentiableOn hmaps
  have hderiv : deriv (fun t : ℂ => f (z + t • v)) 0 = fderiv ℂ f z v := by
    have h1 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using (hf.differentiableAt (closedBall_mem_nhds z hr)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    exact (h1.comp_hasDerivAt (0 : ℂ) h2).deriv
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h_step_22640 hgd.diffContOnCl
    (fun t ht => hb _ (hmaps (sphere_subset_closedBall ht)))
  rw [hderiv] at hest
  calc ‖fderiv ℂ f z v‖ ≤ b / ρ := hest
    _ = b / r * ‖v‖ := by rw [hρ]; field_simp

theorem dist_of_complex_deriv_lem {n : ℕ} {f : (Fin n → ℂ) → ℂ} {c : Fin n → ℂ} {r b : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c (3 * r)))
    (hb : ∀ w ∈ ball c (3 * r), ‖f w‖ ≤ b) :
    LipschitzOnWith (Real.toNNReal (b / r)) f (closedBall c r) := by
  have hsub : ∀ x ∈ closedBall c r, closedBall x r ⊆ ball c (3 * r) := by
    intro x hx w hw
    rw [mem_closedBall] at hx hw
    rw [mem_ball]
    linarith [dist_triangle w x c]
  refine (convex_closedBall c r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℂ)
    (fun x hx => hf.differentiableAt (isOpen_ball.mem_nhds (hsub x hx (mem_closedBall_self hr.le))))
    fun x hx => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (complex_deriv_le_of_dist_lem hr (hf.mono (hsub x hx))
    fun w hw => hb w (hsub x hx hw)).trans (le_max_left _ _)

theorem dist_mem_of_complex_lem_3 {n : ℕ} (c : Fin n → ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : Fin n → ℝ) :
    torusMap c (fun _ => R) θ ∈ closedBall c R := by
  rw [mem_closedBall, dist_pi_le_iff hR]
  intro j
  simp [torusMap, dist_eq_norm, abs_of_nonneg hR]

theorem tendsto_nhds_of_complex_lem_7 {n : ℕ} {F : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    {c : Fin n → ℂ} {R : ℝ} {K : (Fin n → ℂ) → ℂ} (hR : 0 ≤ R)
    (hK : Continuous fun θ => K (torusMap c (fun _ => R) θ))
    (hF : ∀ᶠ k in atTop, ContinuousOn (F k) (closedBall c R))
    (hFg : TendstoUniformlyOn F g atTop (closedBall c R)) :
    Tendsto (fun k => torusIntegral (fun ζ => K ζ * F k ζ) c (fun _ => R)) atTop
      (𝓝 (torusIntegral (fun ζ => K ζ * g ζ) c (fun _ => R))) := by
  have hmem := dist_mem_of_complex_lem_3 c hR
  have hT : Continuous (torusMap c fun _ => R) := by unfold torusMap; fun_prop
  have aux_sym_8786 : ContinuousOn g (closedBall c R) := hFg.continuousOn hF.frequently
  set P : (Fin n → ℝ) → ℂ := fun θ => ∏ i, (R : ℂ) * exp (θ i * I) * I
  have hP : Continuous P := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => 2 * Real.pi)).exists_bound_of_continuousOn
    ((hP.mul hK).continuousOn)
  obtain ⟨G, hG⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn aux_sym_8786
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, fun _ => by positivity⟩)
  have h_step_18966 := Metric.tendstoUniformlyOn_iff.1 hFg 1 one_pos
  simp only [torusIntegral]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * (G + 1)) ?_ ?_ ?_ ?_
  · filter_upwards [hF] with k hk
    exact (hP.smul (hK.mul (hk.comp_continuous hT hmem))).aestronglyMeasurable
  · filter_upwards [h_step_18966] with k hk
    refine ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ => ?_
    have h1 : ‖F k (torusMap c (fun _ => R) θ)‖ ≤ G + 1 := by
      have := hk _ (hmem θ)
      rw [dist_eq_norm] at this
      have h2 := hG _ (hmem θ)
      calc ‖F k _‖ ≤ ‖g _‖ + ‖g _ - F k _‖ := by
            rw [← norm_neg (g _ - _), neg_sub]; exact norm_le_insert' _ _
        _ ≤ G + 1 := by linarith
    calc ‖P θ • (K (torusMap c (fun _ => R) θ) * F k (torusMap c (fun _ => R) θ))‖
        = ‖P θ * K (torusMap c (fun _ => R) θ)‖ * ‖F k (torusMap c (fun _ => R) θ)‖ := by
          rw [smul_eq_mul, ← mul_assoc, norm_mul]
      _ ≤ M * (G + 1) := mul_le_mul (hM θ hθ) h1 (norm_nonneg _) aux_sym_7333
  · exact continuous_const.integrableOn_Icc
  · refine ae_of_all _ fun θ => ?_
    exact tendsto_const_nhds.smul (tendsto_const_nhds.mul (hFg.tendsto_at (hmem θ)))

theorem complex_deriv_of_eventually_lem_4 {n : ℕ} {F : ℕ → (Fin n → ℂ) → ℂ}
    {g : (Fin n → ℂ) → ℂ} {c : Fin n → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (closedBall c R))
    (hFg : TendstoUniformlyOn F g atTop (closedBall c R)) : DifferentiableOn ℂ g (ball c R) := by
  have hFc : ∀ᶠ k in atTop, ContinuousOn (F k) (closedBall c R) :=
    hF.mono fun k hk => hk.continuousOn
  have aux_sym_8786 : ContinuousOn g (closedBall c R) := hFg.continuousOn hFc.frequently
  have hrep : ∀ z ∈ ball c R, g z = ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
      torusIntegral (fun ζ => (∏ j, (ζ j - z j)⁻¹) * g ζ) c (fun _ => R) := by
    intro z hz
    have hK : Continuous fun θ => ∏ j, (torusMap c (fun _ => R) θ j - z j)⁻¹ := by
      refine continuous_finsetProd _ fun j _ => ?_
      refine Continuous.inv₀ (by unfold torusMap; fun_prop) fun θ h0 => ?_
      have hz' : ‖z j - c j‖ < R :=
        (norm_le_pi_norm (z - c) j).trans_lt (by rwa [← dist_eq_norm, ← mem_ball])
      have : z j - c j = (R : ℂ) * exp (θ j * I) := by
        rw [sub_eq_zero] at h0
        rw [← h0]; simp [torusMap]
      rw [this, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR] at hz'
      exact lt_irrefl _ hz'
    have h1 := (tendsto_nhds_of_complex_lem_7 (K := fun ζ => ∏ j, (ζ j - z j)⁻¹) hR.le hK hFc hFg).const_mul ((2 * Real.pi * I : ℂ) ^ n)⁻¹
    have h2 : Tendsto (fun k => F k z) atTop (𝓝 (g z)) :=
      hFg.tendsto_at (ball_subset_closedBall hz)
    refine tendsto_nhds_unique h2 (h1.congr' ?_)
    filter_upwards [hF] with k hk
    exact (MeasureComplexNs11.complex_prod_eq_of_deriv_lem hR hk hz).symm
  exact (MeasureIntegrableNs36.complex_dist_of_continuous_lem hR aux_sym_8786 hrep).differentiableOn

theorem complex_deriv_exists_of_eventually_lem {n : ℕ} {Ω : Set (Fin n → ℂ)} (h_step_54887 : IsOpen Ω)
    (h : ℕ → (Fin n → ℂ) → ℂ)
    (hb : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖h k z‖ ≤ b) : ∃ (g : (Fin n → ℂ) → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧
      DifferentiableOn ℂ g Ω ∧ TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact ⟨0, id, strictMono_id, differentiableOn_empty,
      tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => hx.elim⟩
  choose! s hs b aux_sym_8713 using hb
  obtain ⟨T, h_step_38237, h_step_13241, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable Ω
    (fun y => ball y (s y / 3)) fun _ _ => isOpen_ball
  have aux_sym_6294 : ∀ x ∈ Ω, x ∈ ⋃ y ∈ T, ball y (s y / 3) := fun x hx => by
    rw [hTU]; exact mem_biUnion hx (mem_ball_self (by linarith [hs x hx]))
  obtain ⟨c, rfl⟩ := h_step_13241.exists_eq_range (by
    obtain ⟨x, hx⟩ := aux_sym_8036
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (aux_sym_6294 x hx)
    exact ⟨y, hy⟩)
  have hcover : ∀ x ∈ Ω, ∃ m, x ∈ ball (c m) (s (c m) / 3) := by
    intro x hx
    obtain ⟨y, ⟨m, rfl⟩, hy⟩ := mem_iUnion₂.1 (aux_sym_6294 x hx)
    exact ⟨m, hy⟩
  have h_step_51376 : ∀ m, c m ∈ Ω := fun m => h_step_38237 (mem_range_self m)
  set r : ℕ → ℝ := fun m => s (c m) / 3 with h_step_7004
  have hr : ∀ m, 0 < r m := fun m => by have := hs _ (h_step_51376 m); simp only [h_step_7004]; positivity
  have h_step_52168 : ∀ m, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball (c m) (3 * r m)) ∧
      ∀ z ∈ ball (c m) (3 * r m), ‖h k z‖ ≤ b (c m) := by
    intro m
    have : 3 * r m = s (c m) := by simp only [h_step_7004]; ring
    rw [this]; exact aux_sym_8713 _ (h_step_51376 m)
  have hsub : ∀ m, closedBall (c m) (r m) ⊆ ball (c m) (3 * r m) :=
    fun m => closedBall_subset_ball (by linarith [hr m])
  have h_step_20265 : ∀ m, CompactSpace (closedBall (c m) (r m)) :=
    fun m => isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Φ : ℕ → ∀ m, (closedBall (c m) (r m) →ᵇ ℂ) := fun k m =>
    if hk : ContinuousOn (h k) (closedBall (c m) (r m)) then
      BoundedContinuousFunction.mkOfCompact ⟨(closedBall (c m) (r m)).domRestrict (h k), hk.domRestrict⟩
    else 0
  have hΦ : ∀ k m, ContinuousOn (h k) (closedBall (c m) (r m)) →
      ∀ x : closedBall (c m) (r m), Φ k m x = h k x := by
    intro k m hk x
    simp [Φ, hk]
  have hcomp : ∀ m, IsCompact (closure (range fun k => Φ k m)) := by
    intro m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h_step_52168 m)
    have hsplit : (range fun k => Φ k m) =
        ((fun k => Φ k m) '' Iio N) ∪ ((fun k => Φ k m) '' Ici N) := by
      rw [← image_union, Iio_union_Ici, image_univ]
    rw [hsplit, closure_union]
    refine IsCompact.union ?_ ?_
    · have := ((finite_Iio N).image (fun k => Φ k m)).isCompact
      rwa [this.isClosed.closure_eq]
    · refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) (b (c m)))
        (isCompact_closedBall _ _) _ ?_ ?_
      · rintro f x ⟨k, hk, rfl⟩
        have hk' := hN k hk
        rw [hΦ k m ((hk'.1.mono (hsub m)).continuousOn) x, mem_closedBall, dist_zero_right]
        exact hk'.2 _ (hsub m x.2)
      · refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal (b (c m) / r m)) ?_).equicontinuous
        rintro ⟨f, k, hk, rfl⟩
        have hk' := hN k hk
        have hL := (dist_of_complex_deriv_lem (hr m) hk'.1 hk'.2).to_restrict
        have heq : (⇑(Φ k m)) = (closedBall (c m) (r m)).domRestrict (h k) :=
          funext (hΦ k m ((hk'.1.mono (hsub m)).continuousOn))
        change LipschitzWith _ ⇑(Φ k m)
        rw [heq]; exact hL
  have hS : IsCompact (Set.pi univ fun m => closure (range fun k => Φ k m)) :=
    isCompact_univ_pi hcomp
  obtain ⟨a, -, σ, hσ, hlim⟩ :=
    hS.tendsto_subseq (x := Φ) fun k m _ => subset_closure (mem_range_self k)
  set g : (Fin n → ℂ) → ℂ := fun x => limUnder atTop fun k => h (σ k) x with h_step_39327
  have hunif : ∀ m, TendstoUniformlyOn (fun k => h (σ k)) g atTop (closedBall (c m) (r m)) := by
    intro m
    have hm := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hlim m)
    have aux_sym_398 : ∀ᶠ k in atTop, ContinuousOn (h (σ k)) (closedBall (c m) (r m)) :=
      (hσ.tendsto_atTop.eventually (h_step_52168 m)).mono fun k hk => (hk.1.mono (hsub m)).continuousOn
    have aux_sym_2202 : ∀ x : closedBall (c m) (r m),
        Tendsto (fun k => h (σ k) x) atTop (𝓝 (a m x)) := by
      intro x
      refine (hm.tendsto_at x).congr' ?_
      filter_upwards [aux_sym_398] with k hk
      exact hΦ _ m hk x
    have hga : g ∘ (↑) = ⇑(a m) := funext fun x => (aux_sym_2202 x).limUnder_eq
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, hga, ← tendstoUniformlyOn_univ]
    refine (tendstoUniformlyOn_univ.2 hm).congr ?_
    filter_upwards [aux_sym_398] with k hk
    intro x _
    exact hΦ _ m hk x
  refine ⟨g, σ, hσ, fun x hx => ?_, tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := hcover x hx
    have hd := complex_deriv_of_eventually_lem_4 (hr m)
      ((hσ.tendsto_atTop.eventually (h_step_52168 m)).mono fun k hk => hk.1.mono (hsub m)) (hunif m)
    exact (hd.differentiableAt (isOpen_ball.mem_nhds hm)).differentiableWithinAt
  · obtain ⟨m, hm⟩ := hcover x hx
    exact ⟨closedBall (c m) (r m), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hm) ball_subset_closedBall), hunif m⟩

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2591.AuxNs443
