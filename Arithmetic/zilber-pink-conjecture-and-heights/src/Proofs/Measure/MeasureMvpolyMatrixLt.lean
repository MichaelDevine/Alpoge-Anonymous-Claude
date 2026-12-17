import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem complex_norm_lt_of_dist_lem {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem complex_dist_mem_lem_2 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (complex_norm_lt_of_dist_lem hr ht).trans_le hr1

private theorem complex_lem_69 {κ : Type} {f : ℂ → κ → ℂ} (hf : aux_sym_8435 f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    aux_sym_8435 fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => complex_dist_mem_lem_2 hr hr1 ht)

private theorem complex_lem_25 {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : mvpolyComplexDistDef_12 n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : mvpolyComplexDistDef_12 n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (complex_dist_mem_lem_2 hr hr1 ht)⟩

private theorem complex_lem_225 {τ : ℂ → aux_sym_3628 g} (hτ : AuxNs4853 τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    AuxNs4853 fun t => τ ((r : ℂ) * t) := by
  obtain ⟨h_step_52819, hs, t₁, ht₁, aux_sym_8036⟩ := hτ
  refine ⟨complex_lem_69 (f := aux_sym_6188 τ) h_step_52819 hr hr1, fun t ht => hs _ (complex_dist_mem_lem_2 hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply aux_sym_8036
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (h_step_52819 (a, b)).analyticOnNhd Metric.isOpen_ball
  have aux_sym_398 : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) aux_sym_398 ht₁

private theorem complex_deriv_of_finset_lem_3 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → aux_sym_3628 g} (hτ : aux_sym_8435 (aux_sym_6188 τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_5808 g) (i : aux_sym_6119 g M) :
    DifferentiableOn ℂ (fun t => aux_sym_9136 M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.aux_sym_5811 i).comp h1 (fun t ht => hs t ht)

private theorem complex_deriv_of_finset_lem_2 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → aux_sym_3628 g} (hτ : aux_sym_8435 (aux_sym_6188 τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_5808 g) {f : aux_sym_3628 g → ℂ} (hf : f ∈ F.aux_sym_4243 (aux_sym_9136 M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := complex_deriv_of_finset_lem_3 hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem aux_sym_5361 {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have aux_sym_398 : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ aux_sym_398 ht₂)

private theorem of_subgroup_lem_20 (Γ : Subgroup (aux_sym_5458 g)) (p : aux_sym_3628 g) : (aux_sym_1032 Γ {p}).Countable := by
  have : Countable (AuxNs196 g ℤ) := inferInstanceAs (Countable (aux_sym_6975 g → aux_sym_6975 g → ℤ))
  refine (Set.countable_range fun γ : aux_sym_5458 g => aux_sym_47 γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem dist_of_complex_lem_8 {τ : ℂ → aux_sym_3628 g} (hτ : AuxNs4853 τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨h_step_52819, -, t₁, ht₁, aux_sym_8036⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (Matrix.ext h)
  intro h_step_40890
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((h_step_52819 (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : aux_sym_3628 g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact h_step_40890.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have h_step_32804 : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null h_step_32804 (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem aux_eq_zero_lem_1905 {M : ℕ} {Y Z : Set (aux_sym_3628 g)} (aux_sym_5944 : F.aux_sym_223 (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) Z)
    (h_step_4428 : Y ⊆ Z) :
    {x ∈ aux_sym_5808 g | ∀ f ∈ F.aux_sym_4243 (aux_sym_9136 M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := aux_sym_5944
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (h_step_4428 hy).2 f hf⟩

end aux_sym_9078

theorem aux_sym_9078.AuxNs2023.aux_lem_21400 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_229 → aux_sym_9078.auxDef_11124 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.auxDef_4846 → aux_sym_9078.AuxNs475 → aux_sym_9078.aux_sym_1183 := by
  intro hL2 _ aux_sym_7102 hA2 aux_sym_4840 h_step_37956 hK1 hK2 h_step_11496 hN1 h_step_8688 aux_sym_9572 g M 𝒯 h_step_40404 h_step_109 V 𝔥 N v τ w hV h_step_38998 hw hw1 hw0
    h_step_23906 hadm h_step_23904 hτ
  have h_step_42135 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ aux_sym_9078.aux_sym_5808 g := h_step_38998.2.1 0 h_step_42135
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := h_step_40404.2.2
  have hA := hA2 g M 𝒯 h_step_40404
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => aux_sym_9078.aux_sym_9136 M (τ t) c₀) 0 :=
    ((aux_sym_9078.complex_deriv_of_finset_lem_3 hbase h_step_38998.1 h_step_38998.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds h_step_42135)).continuousAt
  obtain ⟨ε, hε, h_step_40214⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with h_step_7004
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → aux_sym_9078.aux_sym_3628 g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → aux_sym_9078.aux_decl_822 g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => aux_sym_9078.complex_dist_mem_lem_2 hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have h_step_23404 : aux_sym_9078.AuxNs4853 τ₁ := aux_sym_9078.complex_lem_225 h_step_38998 hr hr1
  have h_step_34968 : ∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_9078.aux_sym_9136 M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine h_step_40214 ?_
    rw [dist_zero_right]
    exact (aux_sym_9078.complex_norm_lt_of_dist_lem hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, h_step_28412, hws, h_step_43678⟩ := h_step_109 τ₁ c₀ h_step_23404 h_step_34968
  rw [h0] at h_step_28412 hws h_step_43678
  have h_step_21796 := aux_sym_9572 g 𝔥 𝔩 N v τ₁ w₁ h_step_23404.1 (aux_sym_9078.complex_lem_69 hw hr hr1) (aux_sym_9078.complex_lem_25 hw1 hr hr1)
    (by simpa [hw₁] using hw0) h_step_23906 (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at h_step_21796
  set Y : Set (aux_sym_9078.aux_sym_3628 g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (aux_sym_9078.aux_sym_3628 g) :=
    {x ∈ aux_sym_9078.aux_sym_5808 g | ∀ f ∈ aux_sym_9078.F.aux_sym_4243 (aux_sym_9078.aux_sym_9136 M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have aux_sym_3024 := aux_sym_4840 g M 𝒯 h_step_40404
  have hYX : Y ⊆ aux_sym_9078.aux_sym_5808 g := by
    rintro _ ⟨t, ht, rfl⟩
    exact h_step_23404.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have h_step_12025 : τ 0 ∈ Y := ⟨0, h_step_42135, h0⟩
  have hpW : τ 0 ∈ W := hYW h_step_12025
  have h_step_33703 : aux_sym_9078.F.auxDef_14139 (aux_sym_9078.aux_sym_5808 g) (aux_sym_9078.F.aux_sym_4243 (aux_sym_9078.aux_sym_9136 M)) W := by
    refine (hK2 _ _ _ _ _ aux_sym_3024).1 Y hYX ⟨_, h_step_12025⟩ ?_
    intro f hf f' hf' hff'
    have hd := aux_sym_9078.complex_deriv_of_finset_lem_2 hbase h_step_23404.1 h_step_23404.2.1 hf
    have hd' := aux_sym_9078.complex_deriv_of_finset_lem_2 hbase h_step_23404.1 h_step_23404.2.1 hf'
    rcases aux_sym_9078.aux_sym_5361 hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := aux_sym_9078.aux_eq_zero_lem_1905 hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨h_step_16721, h_step_2336⟩ := h_step_11496 _ _ _ _ _ aux_sym_3024
  have hprime := ((hK2 _ _ _ _ _ aux_sym_3024).2 c₀).1 W h_step_33703 ⟨_, hpW, hc₀⟩
  have h_step_44933 := h_step_2336 W c₀ h_step_33703 ⟨_, hpW, hc₀⟩
  set a := aux_sym_9078.F.dim (aux_sym_9078.aux_sym_5808 g) (aux_sym_9078.F.aux_sym_4243 (aux_sym_9078.aux_sym_9136 M)) W with ha
  have aux_sym_8683 : aux_sym_9078.mvpolyComplexDistDef_12 a fun t => aux_sym_9078.aux_sym_177 M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ aux_sym_9078.F.AuxNs5689 (aux_sym_9078.F.aux_sym_3151 (aux_sym_9078.aux_sym_9136 M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [aux_sym_9078.F.AuxNs5689, not_forall] at hnot
    obtain ⟨R, h_step_26250, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : aux_sym_9078.F.aux_sym_138 (aux_sym_9078.aux_sym_9136 M) c₀ (τ₁ t) ∈
        aux_sym_9078.F.aux_sym_138 (aux_sym_9078.aux_sym_9136 M) c₀ '' {x ∈ W | aux_sym_9078.aux_sym_9136 M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, h_step_34968 t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 h_step_26250) _ hx
    simpa [MvPolynomial.aeval_rename, aux_sym_9078.F.aux_sym_138, aux_sym_9078.aux_sym_177, Function.comp_def] using this
  have h_step_53527 := h_step_43678 _ a h_step_21796 aux_sym_8683
  obtain ⟨h_step_36609, hadm₂, h_step_46885, -, h_step_29470⟩ := (aux_sym_7102 g (τ 0)).2.2.1 𝔩 h_step_28412
  have h_step_5480 := ((aux_sym_7102 g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 h_step_23904.le
  rw [← h_step_5480] at h_step_29470
  have hle : aux_sym_9078.aux_sym_5355 h_step_36609 (τ 0) ≤ aux_sym_9078.sd (τ 0) + a := by omega
  obtain ⟨h_step_16325, h_step_10098, -⟩ := (aux_sym_7102 g (τ 0)).2.1 h_step_36609 hadm₂
  obtain ⟨hS₂, h_step_52440⟩ := (h_step_37956 g M 𝒯 h_step_40404).1 h_step_36609 (τ 0) h_step_16325
  have h_step_39476 : ∀ x : aux_sym_9078.aux_sym_3628 g, aux_sym_9078.aux_sym_47 (1 : aux_sym_9078.aux_sym_5458 g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [aux_sym_9078.aux_sym_345] using ((hL2 g).2.2.1 x).1
  have h_step_49569 : W ⊆ aux_sym_9078.aux_sym_1032 (aux_sym_9078.aux_sym_472 g M) (aux_sym_9078.aux_sym_179 h_step_36609 (τ 0)) := aux_sym_9078.aux_eq_zero_lem_1905 hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (aux_sym_9078.aux_sym_472 g M).one_mem, τ₁ t, ?_, (h_step_39476 _).symm⟩
    rw [← h_step_10098]
    exact h_step_46885 (hws t ht))
  have h_step_9195 : aux_sym_9078.AuxNs5216 (aux_sym_9078.aux_sym_472 g M) (aux_sym_9078.aux_sym_1032 (aux_sym_9078.aux_sym_472 g M) (aux_sym_9078.aux_sym_179 h_step_36609 (τ 0))) :=
    ((h_step_8688 g M 𝒯 h_step_40404).1 _).2 ⟨h_step_36609, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ h_step_16721).2.2.2.1
  obtain ⟨h_step_5929, h_step_663, -⟩ := (aux_sym_7102 g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (h_step_37956 g M 𝒯 h_step_40404).1 ⊥ (τ 0) h_step_5929
  rw [h_step_663] at hO
  have h_step_16311 : aux_sym_9078.aux_sym_1032 (aux_sym_9078.aux_sym_472 g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W h_step_33703.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have h_step_17529 : aux_sym_9078.aux_sym_1032 (aux_sym_9078.aux_sym_472 g M) {τ 0} ≠ W := by
    intro h_step_1576
    exact aux_sym_9078.dist_of_complex_lem_8 h_step_23404
      (((aux_sym_9078.of_subgroup_lem_20 _ _).mono (h_step_1576 ▸ hYW)))
  have h_step_42218 : 1 ≤ a := by
    have := ((hN1 _ _ _ h_step_16721).2.2.2.2 _ hO).2 W h_step_33703 (ssubset_of_subset_of_ne h_step_16311 h_step_17529)
    omega
  refine ⟨W, h_step_33703, hpW, hWV, h_step_42218, fun x hx => ?_⟩
  obtain ⟨h_step_26215, -, -⟩ := (h_step_8688 g M 𝒯 h_step_40404).2.2 x hx.1
  obtain ⟨-, h_step_47992, -⟩ := (h_step_8688 g M 𝒯 h_step_40404).2.2 (τ 0) hps
  have h1 := hmono _ _ (h_step_26215.2 ⟨h_step_9195, h_step_49569 hx⟩)
  have h2 : aux_sym_9078.F.dim (aux_sym_9078.aux_sym_5808 g) (aux_sym_9078.F.aux_sym_4243 (aux_sym_9078.aux_sym_9136 M)) (aux_sym_9078.aux_sym_3023 M (τ 0)) = aux_sym_9078.sd (τ 0) := h_step_47992
  have h3 : aux_sym_9078.F.dim (aux_sym_9078.aux_sym_5808 g) (aux_sym_9078.F.aux_sym_4243 (aux_sym_9078.aux_sym_9136 M)) (aux_sym_9078.aux_sym_1032 (aux_sym_9078.aux_sym_472 g M) (aux_sym_9078.aux_sym_179 h_step_36609 (τ 0))) =
      aux_sym_9078.aux_sym_5355 h_step_36609 (τ 0) := h_step_52440
  omega
