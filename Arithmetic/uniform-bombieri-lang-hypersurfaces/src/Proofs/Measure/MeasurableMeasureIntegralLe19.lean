import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

theorem le_of_complex_lem_55 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ AuxNs5459.aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem aux_lem_5781 : auxDef_5090 := by
  classical
  intro aux_sym_6199 aux_sym_8456 aux_sym_8632 density aux_sym_8699 aux_sym_10623 h_step_16130
  obtain ⟨c0, hc0⟩ := h_step_16130
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, h_step_52168, hp, hbase, h_step_52819, h_step_42243⟩ := aux_sym_8699 (n + 1) X U hU
  have aux_sym_7778 := aux_sym_6199.germ (n + 1) U.Ω C h_step_52168
  have hdom : ∀ x : U.Ω, x ∈ C.aux_sym_94 := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.aux_sym_8435 h → Continuous h := by
    intro h hh
    have h1 := (aux_sym_7778.smooth ℂ h (aux_sym_7778.aux_sym_5811 h hh).1).1
    have h2 : C.aux_sym_94 = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have aux_sym_2439 : ∀ x : X, 0 ≤ aux_sym_273 g x := fun x => le_of_complex_lem_55 _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + aux_sym_273 g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).aux_sym_127 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).aux_decl_192 g c m x).toNNReal
    with hM
  have h_step_51029 : ∀ k, C.aux_decl_1008 (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.aux_sym_94, ∃ ψ : AuxNs5459.AuxStruct22 (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ AuxNs5459.aux_sym_3547 ψ (C.p x) v := by
      intro x hx
      let G : AuxNs5459.AuxStruct22 (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (aux_sym_7778.aux_sym_5811 (fun y : U.Ω => g i y) ((h_step_52819 (g i)).1 (hg i))).2.1 x hx
      have L1 := (aux_sym_8632 (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (aux_sym_8632 (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + AuxNs5459.aux_sym_1914 (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + AuxNs5459.aux_sym_1914 (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [aux_sym_7778.eventually_nhds_fld x hx] with ξ hξ
        simp only [Function.comp_apply, φ, AuxNs2555.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + AuxNs5459.aux_sym_1914 (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : AuxNs5459.AuxStruct22 (n + 1) =>
            Real.log (1 + AuxNs5459.aux_sym_1914 (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (aux_sym_6199.second.fld_240 (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (aux_sym_6199.second.fld_240 (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have aux_sym_7858 := (aux_sym_6199.second.fld_240 (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 aux_sym_7858
        rw [aux_sym_7858, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ AuxNs5459.aux_sym_3547 (φ k ∘ C.sec x) (C.p x) v
      rw [(aux_sym_6199.second.fld_149 (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l aux_sym_8910 x
    simp only [φ]
    have := aux_sym_2439 (x : X)
    gcongr
  have h_step_45126 : C.complexDerivDef_27 a fun x => f x := (aux_sym_10623 n X U C a hp).1 f hf.1
  have aux_sym_4595 : ∀ k, C.aux_sym_7183 a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((aux_sym_10623 n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).aux_decl_192 g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + AuxNs5459.aux_sym_1914 (C.p x) := by
      have := le_of_complex_lem_55 (C.p x); linarith
    have hd := density (f x) (aux_sym_273 g (x : X)) c (1 + AuxNs5459.aux_sym_1914 (C.p x)) m (aux_sym_2439 x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + aux_sym_273 g (x : X)) +
            m * Real.log (1 + AuxNs5459.aux_sym_1914 (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, AuxNs2555.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + aux_sym_273 g (x : X)) +
              m * Real.log (1 + AuxNs5459.aux_sym_1914 (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [aux_sym_2191.aux_decl_192, aux_sym_2191.slice]
          rw [← hp x]
          have h1 := (aux_sym_8456 n a).1 (C.p x)
          have h2 := le_of_complex_lem_55 (Fin.tail (C.p x) : AuxNs5459.AuxStruct22 n)
          have h3 : AuxNs5459.aux_sym_1914 (Fin.tail (C.p x) : AuxNs5459.AuxStruct22 n) ≤
              AuxNs5459.aux_sym_1914 (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', h_step_45193, h_step_26859, h_step_5346⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M h_step_52168 hbase h_step_51029 hanti h_step_45126 aux_sym_4595
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have h_step_36299 : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have h_step_41371 := hcont F' h_step_45193
  have aux_sym_8786 : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((h_step_52819 (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => aux_sym_273 g (x : X) := by
    simp only [aux_sym_273, AuxNs5459.aux_sym_1914]
    exact continuous_finsetSum _ fun i _ => ((aux_sym_8786 i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact h_step_52168.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + AuxNs5459.aux_sym_1914 (C.p x) := by
      have := le_of_complex_lem_55 (C.p x); linarith
    have hd := density (F' x) (aux_sym_273 g (x : X)) c (1 + AuxNs5459.aux_sym_1914 (C.p x)) (m + 1) (aux_sym_2439 x) hc ht
    have h_step_53958 : F x = F' x := congrFun h_step_36299 x
    rw [h_step_53958]
    simp only [aux_sym_2191.aux_decl_192]
    rw [← hp x, ← hd]
    have aux_sym_4200 : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + aux_sym_273 g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + AuxNs5459.aux_sym_1914 (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [AuxNs2555.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, aux_sym_4200]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x from
        funext fun x => by rw [← congrFun h_step_36299 x]]
    simp only [aux_sym_2191.aux_decl_192]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (aux_sym_273 g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + AuxNs5459.aux_sym_1914 (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [AuxNs5459.aux_sym_1914]
      fun_prop
    exact (h_step_41371.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + AuxNs5459.aux_sym_1914 a) *
        (U.slice a).aux_sym_127 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).aux_decl_192 g c m x := by
    rw [h_step_42243 _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := h_step_5346
  refine ⟨F, ⟨(h_step_52819 F).2 (by rw [h_step_36299]; exact h_step_45193), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨h_step_30220, hx0⟩ := hx
  have := h_step_26859 ⟨x, h_step_30220⟩ (hdom _) (by
    rw [hp]
    simp only [aux_sym_3447]
    exact sub_eq_zero.mpr hx0)
  simp [F, h_step_30220]
  exact this

end aux_sym_5167.aux_sym_7962.AuxNs289
