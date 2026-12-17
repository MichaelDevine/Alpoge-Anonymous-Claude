import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs4231

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547)

def aux_sym_10216 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma deriv_lem_7 (x : ℝ) : HasDerivAt aux_sym_10216 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_eq_lem_3 : deriv aux_sym_10216 = Real.smoothTransition :=
  funext fun x => (deriv_lem_7 x).deriv

lemma aux_lem_16328 : ContDiff ℝ ∞ aux_sym_10216 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (deriv_lem_7 x).differentiableAt, ?_⟩
  rw [deriv_eq_lem_3]
  exact Real.smoothTransition.contDiff

lemma aux_eq_zero_lem_806 {x : ℝ} (hx : x ≤ 0) : aux_sym_10216 x = 0 := by
  unfold aux_sym_10216
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma aux_le_lem_4470 (x : ℝ) : 0 ≤ aux_sym_10216 x := by
  rcases le_total x 0 with hx | hx
  · rw [aux_eq_zero_lem_806 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma aux_le_lem_3404 {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ aux_sym_10216 x := by
  unfold aux_sym_10216
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma aux_le_lem_115 : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma aux_lem_2878 (n : ℕ) : ContDiff ℝ ∞ (fun y : AuxStruct22 n => aux_sym_1914 y) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma aux_sym_6697 {n : ℕ} (v : AuxStruct22 n) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end AuxNs4231

theorem AuxNs4231 : auxDef_7267 := by
  intro aux_sym_6199 n B Q hB hQ h_step_16276
  obtain ⟨h_step_1106, ρ, h_step_38953, h_step_33735, h_step_43467⟩ := hB
  obtain ⟨-, -, hchain, h_step_36865⟩ := aux_sym_6199.aux_sym_3547
  have h2 := AuxNs4231.aux_le_lem_115
  have hN := AuxNs4231.aux_lem_2878 n
  have hrs := h_step_38953.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + AuxNs5459.aux_sym_1914 y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono h_step_16276)
  have h_step_36346 : ∀ y ∈ Q, ρ y + AuxNs5459.aux_sym_1914 y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (AuxNs5459.AuxStruct22 n) := B ∩ (fun y => ρ y + AuxNs5459.aux_sym_1914 y) ⁻¹' Set.Iio (c + 2)
    with h_step_15761
  have hK := h_step_43467 (c + 2)
  have h_step_41356 : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have h_step_40701 : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + AuxNs5459.aux_sym_1914 y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono h_step_41356).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset h_step_40701 Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + AuxNs5459.aux_sym_1914 y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := AuxNs4231.aux_sym_6697 y
    have h1 : ρ y + AuxNs5459.aux_sym_1914 y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have h_step_38074 := closure_minimal hGK h_step_40701
  have h_step_2902 : ∀ y ∈ B, ∀ v,
      AuxNs5459.aux_sym_3547 (fun z => AuxNs4231.aux_sym_10216 (ρ z + AuxNs5459.aux_sym_1914 z - c)) y v =
      Real.smoothTransition (ρ y + AuxNs5459.aux_sym_1914 y - c) *
        (AuxNs5459.aux_sym_3547 ρ y v + AuxNs5459.aux_sym_1914 v) +
      deriv Real.smoothTransition (ρ y + AuxNs5459.aux_sym_1914 y - c) *
        ‖AuxNs5459.aux_sym_310 (fun z => ((ρ z + AuxNs5459.aux_sym_1914 z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have h_step_2562 : ContDiffAt ℝ 2 ρ y := (h_step_38953.contDiffAt (h_step_1106.mem_nhds hy)).of_le h2
    have h_step_25476 : ContDiffAt ℝ 2 (fun z : AuxNs5459.AuxStruct22 n => AuxNs5459.aux_sym_1914 z) y :=
      hN.contDiffAt.of_le h2
    have h_step_52497 : ContDiffAt ℝ 2 (fun z => ρ z + AuxNs5459.aux_sym_1914 z) y := h_step_2562.add h_step_25476
    have e1 := aux_sym_6199.second.fld_240 n (fun z => ρ z + AuxNs5459.aux_sym_1914 z) (fun _ => c) c y v h_step_52497
      contDiffAt_const
    have e2 := aux_sym_6199.second.fld_240 n ρ AuxNs5459.aux_sym_1914 c y v h_step_2562 h_step_25476
    have aux_sym_7858 : AuxNs5459.aux_sym_3547 (fun z => ρ z + AuxNs5459.aux_sym_1914 z - c) y v =
        AuxNs5459.aux_sym_3547 ρ y v + AuxNs5459.aux_sym_1914 v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (h_step_36865 n y v).1] at this
      calc AuxNs5459.aux_sym_3547 (fun z => ρ z + AuxNs5459.aux_sym_1914 z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + AuxNs5459.aux_sym_1914 z - c) y := h_step_52497.sub contDiffAt_const
    have aux_sym_755 := hchain (AuxNs5459.AuxStruct22 n) AuxNs4231.aux_sym_10216 (fun z => ρ z + AuxNs5459.aux_sym_1914 z - c) y v
      hfy (AuxNs4231.aux_lem_16328.contDiffAt.of_le h2)
    rw [AuxNs4231.deriv_eq_lem_3, aux_sym_7858] at aux_sym_755
    exact aux_sym_755
  refine ⟨G, fun y => AuxNs4231.aux_sym_10216 (ρ y + AuxNs5459.aux_sym_1914 y - c),
    hrc.isOpen_inter_preimage h_step_1106 isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure h_step_38074,
    fun y hy => (h_step_38074 hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨h_step_16276 hy, show ρ y + AuxNs5459.aux_sym_1914 y < c + 2 by linarith [h_step_36346 y hy]⟩
  · exact AuxNs4231.aux_lem_16328.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact AuxNs4231.aux_eq_zero_lem_806 (by linarith [h_step_36346 y hy])
  · intro y hy
    refine ⟨AuxNs4231.aux_le_lem_4470 _, fun v => ?_⟩
    rw [h_step_2902 y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + AuxNs5459.aux_sym_1914 y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + AuxNs5459.aux_sym_1914 y - c)
    have h3 := h_step_33735 y hy v
    have h4 := AuxNs4231.aux_sym_6697 v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + AuxNs5459.aux_sym_1914 y - c := by
      have h : ¬ (ρ y + AuxNs5459.aux_sym_1914 y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := AuxNs4231.aux_le_lem_3404 (by linarith : (1 : ℝ) ≤ ρ y + AuxNs5459.aux_sym_1914 y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [h_step_2902 y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + AuxNs5459.aux_sym_1914 y - c)
    have h3 := h_step_33735 y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs289
