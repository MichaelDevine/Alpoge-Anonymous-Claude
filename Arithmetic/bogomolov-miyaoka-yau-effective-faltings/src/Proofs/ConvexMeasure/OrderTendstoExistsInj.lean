import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

private lemma tendsto_exists_of_inj_lem {m : ℕ} {Y : ℂ → Space2 (m + 2)} (h_step_hyp_58956 : ∀ i, MeromorphicAt (fun s => Y s i) 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) :
    ∃ (n : ℤ) (V : ℂ → Space2 (m + 2)) (w : Space2 (m + 2)), (∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 w) ∧ ∃ i j, w i ≠ w j := by
  have hfin : ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 ≠ ⊤ := by
    intro i hi htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨s, hs, hs0⟩ := (htop.and hinj).exists
    exact hi (hs0.1 (hs.trans hs0.2.symm))
  obtain ⟨ord, h_step_hyp_1998⟩ : ∃ ord : Fin (m + 2) → ℤ,
      ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = ord i := by
    have hex : ∀ i, ∃ k : ℤ, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = k := by
      intro i
      by_cases hi : i = 0
      · exact ⟨0, fun h => (h hi).elim⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin i hi)
        exact ⟨k, fun _ => hk.symm⟩
    choose ord h_step_hyp_30152 using hex
    exact ⟨ord, h_step_hyp_30152⟩
  have coeff_ne_zero_of_val_lem : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty := ⟨1, by simp⟩
  obtain ⟨j₀, prop_fld_236, h_step_hyp_13510⟩ := Finset.exists_mem_eq_inf' coeff_ne_zero_of_val_lem ord
  have artin_galois_exists_of_submodule_matrix_lem : ∀ i, i ≠ 0 → ord j₀ ≤ ord i := fun i hi =>
    h_step_hyp_13510 ▸ Finset.inf'_le _ (by simp [hi])
  have h_ne_zero_hyp_1524 : j₀ ≠ 0 := (Finset.mem_erase.mp prop_fld_236).1
  have hlim : ∀ i, ∃ wi : ℂ, Tendsto (fun s => s ^ (-ord j₀) * Y s i) (𝓝[≠] 0) (𝓝 wi) ∧
      (i = 0 → wi = 0) ∧ (i = j₀ → wi ≠ 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨0, ?_, fun _ => rfl, fun h => (h_ne_zero_hyp_1524 h.symm).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hinj] with s hs
      simp [hs.2]
    · obtain ⟨g, hg, hg0, h_norm_hyp_92⟩ := (meromorphicOrderAt_eq_int_iff (h_step_hyp_58956 i)).mp (h_step_hyp_1998 i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (artin_galois_exists_of_submodule_matrix_lem i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => (hi h).elim, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [h_norm_hyp_92, self_mem_nhdsWithin] with s hs hs0
        have h_ne_zero_hyp_1960 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ h_ne_zero_hyp_1960, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
  choose w hw using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * Y s i, w, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hw i).1, j₀, 0, ?_⟩
  · show Y s i = s ^ ord j₀ * (s ^ (-ord j₀) * Y s i)
    rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]
  · rw [(hw 0).2.1 rfl]
    exact (hw j₀).2.2 rfl

private lemma convex_measure_eq_of_tendsto_log_lem_2 {m : ℕ} {Y V : ℂ → Space2 m} {w : Space2 m} {n : ℤ} {a : ℝ}
    (h_step_hyp_15554 : ∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 w)) (hw : w ≠ 0)
    (h : IsLogNormAbsEventuallyPred Y (fun y => Real.log (matrixNormSumDef y)) a) : a = n := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous (fun v : Space2 m => matrixNormSumDef v) := by
    unfold matrixNormSumDef
    fun_prop
  have hpos : 0 < matrixNormSumDef w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    unfold matrixNormSumDef
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => matrixNormSumDef (V s)) (𝓝[≠] 0) (𝓝 (matrixNormSumDef w)) := (hcont.tendsto w).comp hV
  have diff_on_diff_exists_lem_8 : Tendsto (fun s => Real.log (matrixNormSumDef (V s))) (𝓝[≠] 0) (𝓝 (Real.log (matrixNormSumDef w))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  have hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < matrixNormSumDef (V s) ∧
      |Real.log (matrixNormSumDef (V s))| ≤ |Real.log (matrixNormSumDef w)| + 1 := by
    refine (hN.eventually (lt_mem_nhds hpos)).and ?_
    filter_upwards [diff_on_diff_exists_lem_8.eventually (Metric.closedBall_mem_nhds _ one_pos)] with s hs
    rw [Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (Real.log (matrixNormSumDef (V s))) (Real.log (matrixNormSumDef w))]
  have coreArithmeticDef_2274 : ∀ s ≠ (0 : ℂ), 0 < matrixNormSumDef (V s) → Real.log (matrixNormSumDef (Y s)) - a * Real.log (‖s‖ ^ 2) =
      2 * (n - a) * Real.log ‖s‖ + Real.log (matrixNormSumDef (V s)) := by
    intro s hs hVs
    have h_step_hyp_41780 : matrixNormSumDef (Y s) = (‖s‖ ^ n) ^ 2 * matrixNormSumDef (V s) := by
      unfold matrixNormSumDef
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_step_hyp_15554 s hs i, norm_mul, norm_zpow, mul_pow]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [h_step_hyp_41780, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hbot : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_contra coeff_ne_zero_of_val_lem
  have hna : 0 < |(n : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem))
  have hlt : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Real.log ‖s‖ < -((c + |Real.log (matrixNormSumDef w)| + 1) / (2 * |(n : ℝ) - a|)) - 1 :=
    hbot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hs0, ⟨h_lt_hyp_1538, hVK⟩, hcs, hls⟩ := (eventually_mem_nhdsWithin.and (hK.and (hc.and hlt))).exists
  have h_ne_zero_hyp_1960 : s ≠ 0 := hs0
  have hcs' : |Real.log (matrixNormSumDef (Y s)) - a * Real.log (‖s‖ ^ 2)| ≤ c := hcs
  rw [coreArithmeticDef_2274 s h_ne_zero_hyp_1960 h_lt_hyp_1538] at hcs'
  have h1 : |2 * ((n : ℝ) - a) * Real.log ‖s‖| ≤ c + |Real.log (matrixNormSumDef w)| + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hcs'
    obtain ⟨h3, h4⟩ := abs_le.mp hVK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |Real.log ‖s‖| ≤ (c + |Real.log (matrixNormSumDef w)| + 1) / (2 * |(n : ℝ) - a|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [neg_abs_le (Real.log ‖s‖)]

private lemma convex_measure_eventually_lem_152 {m : ℕ} {w : Space2 m} (hw : ∃ i j, w i ≠ w j) :
    ∃ (S : Finset (Fin m)) (φ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ᶠ v in 𝓝 w, CoreArithmeticNs82 S v φ := by
  obtain ⟨i, j, hij⟩ := hw
  set φ := Complex.arg (w j - w i)
  set h : Fin m → ℝ := fun k => (Complex.exp (-φ * Complex.I) * w k).re
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set μ := Finset.univ.inf' coeff_ne_zero_of_val_lem h
  have hμ : ∀ k, μ ≤ h k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hji : h i < h j := by
    have hz : Complex.exp (-φ * Complex.I) * (w j - w i) = (‖w j - w i‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w j - w i)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp [φ]
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hz
    simp only [mul_sub, Complex.sub_re, Complex.ofReal_re] at core_arithmetic_eq_of_has_deriv_lem_2
    have : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    simp only [h]
    linarith
  refine ⟨Finset.univ.filter fun k => h k = μ, φ, ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' coeff_ne_zero_of_val_lem h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  · intro hS
    have hj : j ∈ Finset.univ.filter fun k => h k = μ := by
      rw [hS]
      exact Finset.mem_univ j
    have h_le_hyp_7486 : h j = μ := (Finset.mem_filter.mp hj).2
    linarith [hμ i]
  · have core_arithmetic_eq_lem_7230 : ∀ k l, ∀ᶠ v in 𝓝 w, k ∈ Finset.univ.filter (fun k => h k = μ) →
        l ∉ Finset.univ.filter (fun k => h k = μ) → 0 < (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
      intro k l
      by_cases hk : k ∈ Finset.univ.filter (fun k => h k = μ)
      · by_cases hl : l ∈ Finset.univ.filter (fun k => h k = μ)
        · exact Eventually.of_forall fun _ _ hl' => absurd hl hl'
        · have h_step_hyp_3918 : h k = μ := (Finset.mem_filter.mp hk).2
          have h_step_hyp_36690 : h l ≠ μ := fun e => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          have hpos : 0 < (Complex.exp (-φ * Complex.I) * (w l - w k)).re := by
            have := lt_of_le_of_ne (hμ l) (Ne.symm h_step_hyp_36690)
            simp only [h] at h_step_hyp_3918 this
            rw [mul_sub, Complex.sub_re]
            linarith
          have hcont : Continuous fun v : Space2 m => (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
            fun_prop
          exact (hcont.tendsto w |>.eventually_const_lt hpos).mono fun v core_arithmetic_eq_lem_15176 _ _ => core_arithmetic_eq_lem_15176
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (core_arithmetic_eq_lem_7230 k)] with v core_arithmetic_eq_lem_15176
    exact fun k hk l hl => core_arithmetic_eq_lem_15176 k l hk hl

private lemma convex_measure_eq_lem_5146 {m : ℕ} {S : Finset (Fin m)} {v : Space2 m} {φ r θ : ℝ} (n : ℤ) (hr : 0 < r)
    (h : CoreArithmeticNs82 S v φ) : CoreArithmeticNs82 S (fun i => circleMap 0 r θ ^ n * v i) (φ + n * θ) := by
  intro i hi j hj
  have he : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-φ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) *
      (circleMap 0 r θ ^ n * v j - circleMap 0 r θ ^ n * v i) =
      ((r ^ n : ℝ) : ℂ) * (Complex.exp (-φ * Complex.I) * (v j - v i)) := by
    rw [← he, circleMap, zero_add, mul_zpow, Complex.ofReal_zpow]
    ring
  rw [key, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos hr n) (h i hi j hj)

private lemma convex_measure_eq_lem_5834 {E T : Type} (c : T → T → ℝ) (b : E × ℝ → T)
    (h : ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1) (e : E) (φ : ℝ) (t : T) (n : ℤ) :
    c t (b (e, φ + 2 * Real.pi * n)) = c t (b (e, φ)) + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h e (φ + 2 * Real.pi * k) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * ((k : ℝ) + 1) = φ + 2 * Real.pi * k + 2 * Real.pi by ring, h1, ih]
    ring
  | pred k ih =>
    have h1 := h e (φ + 2 * Real.pi * (-(k : ℝ) - 1)) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = φ + 2 * Real.pi * -(k : ℝ) by ring, ih] at h1
    linarith

private lemma convex_measure_eq_of_cont_lem_42 {X T : Type} [TopologicalSpace X] (b : X → T) (p : ℝ → X) {l : ℝ} (hl : 0 ≤ l)
    (hp : ContinuousOn p (Icc 0 l)) (h : ∀ θ ∈ Icc 0 l, ∀ᶠ x in 𝓝 (p θ), b x = b (p θ)) : b (p l) = b (p 0) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : ContinuousOn (b ∘ p) (Icc 0 l) := fun θ hθ => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hp θ hθ).tendsto.eventually (h θ hθ)
  exact isPreconnected_Icc.constant hc ⟨hl, le_rfl⟩ ⟨le_rfl, hl⟩

theorem convex_measure_eq_lem_814 : IsLogInjEventuallyPred := by
  intro d A Y a h_step_hyp_58956 hinj h_step_hyp_30152
  obtain ⟨n, V, w, h_step_hyp_15554, hV, i₀, j₀, hij⟩ := tendsto_exists_of_inj_lem h_step_hyp_58956 hinj
  have hw0 : w ≠ 0 := fun h => hij (by simp [h])
  have ha : a = n := convex_measure_eq_of_tendsto_log_lem_2 h_step_hyp_15554 hV hw0 h_step_hyp_30152
  obtain ⟨S, φ, hS, h_mvpoly_poly_hyp_42, h_step_hyp_9082⟩ := convex_measure_eventually_lem_152 ⟨i₀, j₀, hij⟩
  obtain ⟨b, h_step_hyp_24948, h_step_hyp_53642, h_step_hyp_2454⟩ := A.fix S hS h_mvpoly_poly_hyp_42
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ CoreArithmeticNs82 S (V s) φ :=
    (hinj.mono fun s h => h.1).and (hV.eventually h_step_hyp_9082)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr γ hγ h_step_hyp_6636 g hg
  have matrix_linear_exists_lem_288 : ∀ θ ∈ Icc 0 (2 * Real.pi), Function.Injective (A.q (γ θ)) ∧
      CoreArithmeticNs82 S (A.q (γ θ)) (φ + n * θ) := by
    intro θ hθ
    have hs0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.1.ne'
    have h_norm_lt_hyp_12 : dist (circleMap 0 r θ) 0 < ε := by
      rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hball h_norm_lt_hyp_12 hs0
    have hY : Y (circleMap 0 r θ) = fun i => circleMap 0 r θ ^ n * V (circleMap 0 r θ) i :=
      funext (h_step_hyp_15554 _ hs0)
    rw [h_step_hyp_6636 θ hθ]
    refine ⟨h1, ?_⟩
    rw [hY]
    exact convex_measure_eq_lem_5146 n hr.1 h2
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have IsTensorLiouvillePropPred10 := convex_measure_eq_of_cont_lem_42 b (fun θ => (γ θ, φ + n * θ)) h2π
    (hγ.prodMk (by fun_prop : Continuous fun θ : ℝ => φ + n * θ).continuousOn)
    (fun θ hθ => h_step_hyp_24948 _ (matrix_linear_exists_lem_288 θ hθ).1 (matrix_linear_exists_lem_288 θ hθ).2)
  simp only [mul_zero, add_zero, hg, h_step_hyp_53642] at IsTensorLiouvillePropPred10
  refine ⟨b (γ 0, φ + 2 * Real.pi * n), fun t => ?_⟩
  have h_step_hyp_31850 := convex_measure_eq_lem_5834 A.c b h_step_hyp_2454 (γ 0) φ t n
  rw [show φ + n * (2 * Real.pi) = φ + 2 * Real.pi * n by ring] at IsTensorLiouvillePropPred10
  rw [IsTensorLiouvillePropPred10, h_step_hyp_31850, ha]
  ring

end Arithmetic2.MilnorWood.Order
