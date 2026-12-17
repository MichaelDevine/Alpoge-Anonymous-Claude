import Proofs.MvPolynomial.MvpolyLinearMapComplex7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6332.AuxNs2739
open MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
theorem aux_lem_10531 : mvpolyComplexDef_14 := fun N κ μ _ _ Ω θ k a₀ op aux_sym_5420 li aux_sym_5270 h aux_sym_1850 => ⟨aux_decl_173 aux_sym_5270 h aux_sym_1850, fun a g v m q₀ r => by
  have cn := (eq_of_complex_lem_806 g.hom aux_sym_5270 Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ aux_sym_10149 Ω fun v => AuxNs283 a₀ (θ v)) →
      aux_sym_5591 (AuxNs283 a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), aux_sym_5591 (AuxNs283 a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' aux_sym_1850 m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (complex_analytic_lem_75 P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have aux_sym_9222 : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ AuxNs283 P, a1.comp (complex_analytic_lem_75 P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, aux_sym_2778, r⟩
      have := (c y aux_sym_2778 q r).2 h2
      exact aux_sym_283 (aux_lem_29780 h (aux_sym_283 (h1 ⟨y, aux_sym_2778, this⟩) (aux_sym_6886 this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp aux_sym_9222)).eventually a3, aux_sym_9222.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • AuxNs283 a (θ u)) v := ((complex_analytic_lem_75 a _).comp (aux_sym_5420 v m)).fun_const_smul
  have e0 : Ψ (s • AuxNs283 a (θ v)) = v₀ := aux_sym_5404.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • AuxNs283 a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ aux_sym_8407.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have aux_sym_5336 : ∀ᶠ u in 𝓝 v, aux_sym_5591 (AuxNs283 a₀ (θ (Φ u))) (AuxNs283 a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually aux_sym_6691, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ aux_sym_283 (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (aux_sym_6886 ⟨s, s0, rfl⟩)
  obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_4602 f2 fun w aux_sym_6643 => by
    obtain ⟨l, rfl, d⟩ := aux_sym_215 v w
    have aux_sym_4070 := d.continuousAt.tendsto
    have d1 := (aux_sym_5420 _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((complex_analytic_lem_75 a₀ _).comp (aux_sym_5420 _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [aux_sym_6643, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := aux_sym_5336.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_1850 _ m₀).1
    have aux_sym_7858 := fun i => aux_decl_271 (((aux_lem_313 d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((aux_lem_313 d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((aux_sym_4070.eventually aux_sym_5336).mono fun t ⟨s, _, e⟩ => by
        show AuxNs283 a (θ (l t)) i * AuxNs283 a₀ (θ (Φ (l t))) j - AuxNs283 a (θ (l t)) j * AuxNs283 a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at aux_sym_7858 e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * AuxNs283 a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 aux_sym_5270.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, aux_sym_6713, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, aux_sym_5591 (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.aux_sym_8220 _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := aux_decl_271 (aux_lem_313 g1 G) ((g2.and (aux_sym_4070.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [aux_sym_6713] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, aux_sym_7523 (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [aux_sym_7858, ← hb, show eval (θ (l 0)) (a i) = c * AuxNs283 a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have aux_sym_5663 := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 aux_sym_6713.symm
    rw [map_zero] at aux_sym_5663
    exact d.unique (aux_sym_5663.congr_of_eventuallyEq ((((aux_sym_4070.prodMk_nhds (aux_sym_6713 ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have aux_sym_755 : J v₀ = v := e1 ▸ aux_sym_4350.self_of_nhds
  rw [e1] at aux_sym_7167 aux_sym_725
  have t1 : Tendsto Ψ (𝓝 (s • AuxNs283 a (θ v))) (𝓝 v₀) := e0 ▸ aux_sym_8407.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := aux_sym_755 ▸ aux_sym_7167.continuousAt.tendsto
  have aux_sym_9222 : Tendsto Prod.fst (𝓝 (v, s • AuxNs283 a (θ v))) (𝓝 v) := continuousAt_fst
  have aux_sym_8421 : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, aux_sym_7167.comp_of_eq aux_sym_8407 e0, ?_, ?_⟩
  · filter_upwards [aux_sym_6691, t1.eventually aux_sym_725, (t2.comp t1).eventually aux_sym_5336] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact aux_sym_283 (aux_sym_6886 h3) (h1 (cn.le u))
  · filter_upwards [((aux_sym_8421.comp aux_sym_9222).prodMk_nhds continuousAt_snd).eventually aux_sym_5404, aux_sym_9222.eventually aux_sym_5336, aux_sym_9222.eventually aux_sym_4350] with z h1 h2 h3 u
    exact (congrArg J (h1 (aux_sym_283 h2 u))).trans h3⟩

end aux_sym_4729.AuxNs6332.AuxNs2739
