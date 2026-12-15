import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem norm_lt_lem_94 {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem complex_analytic_mem_lem_8 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (norm_lt_lem_94 hr ht).trans_le hr1

private theorem complex_analytic_eq_lem_188 {κ : Type} {f : ℂ → κ → ℂ} (hf : ComplexAnalyticNs154 f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ComplexAnalyticNs154 fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => complex_analytic_mem_lem_8 hr hr1 ht)

private theorem complex_analytic_eq_lem_82 {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : IsMvpolyPolyMatrixExistsPred142 n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : IsMvpolyPolyMatrixExistsPred142 n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (complex_analytic_mem_lem_8 hr hr1 ht)⟩

private theorem complex_analytic_eq_lem_630 {τ : ℂ → ArtinGaloisNs1088 g} (hτ : ArtinGaloisNs2220 τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ArtinGaloisNs2220 fun t => τ ((r : ℂ) * t) := by
  obtain ⟨h_step_hyp_59684, hs, t₁, ht₁, coeff_ne_zero_of_val_lem⟩ := hτ
  refine ⟨complex_analytic_eq_lem_188 (f := artinGaloisDef_934 τ) h_step_hyp_59684 hr hr1, fun t ht => hs _ (complex_analytic_mem_lem_8 hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply coeff_ne_zero_of_val_lem
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (h_step_hyp_59684 (a, b)).analyticOnNhd Metric.isOpen_ball
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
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
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) matrix_linear_eq_of_mvpoly_poly_lem_12 ht₁

private theorem diff_on_diff_eq_lem_42 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → ArtinGaloisNs1088 g} (hτ : ComplexAnalyticNs154 (artinGaloisDef_934 τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ absDef_314 g) (i : MatrixLinearNs1568 g M) :
    DifferentiableOn ℂ (fun t => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.artin_galois_prop_lem_1672 i).comp h1 (fun t ht => hs t ht)

private theorem diff_on_diff_eq_lem_36 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → ArtinGaloisNs1088 g} (hτ : ComplexAnalyticNs154 (artinGaloisDef_934 τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ absDef_314 g) {f : ArtinGaloisNs1088 g → ℂ} (hf : f ∈ F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := diff_on_diff_eq_lem_42 hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem complex_analytic_eq_zero_of_diff_on_diff_lem {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ matrix_linear_eq_of_mvpoly_poly_lem_12 ht₂)

private theorem complex_analytic_eq_lem_642 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (p : ArtinGaloisNs1088 g) : (abelian_heights_le_lem_94 Γ {p}).Countable := by
  have : Countable (AbelianHeightsNs14 g ℤ) := inferInstanceAs (Countable (artinGaloisDef_1040 g → artinGaloisDef_1040 g → ℤ))
  refine (Set.countable_range fun γ : IsMultiplicativeSpectrumPoint g => arithmeticAction γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem complex_analytic_not_lem {τ : ℂ → ArtinGaloisNs1088 g} (hτ : ArtinGaloisNs2220 τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨h_step_hyp_59684, -, t₁, ht₁, coeff_ne_zero_of_val_lem⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (Matrix.ext h)
  intro h_card_hyp_132
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((h_step_hyp_59684 (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : ArtinGaloisNs1088 g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact h_card_hyp_132.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have h_card_eq_hyp_50 : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null h_card_eq_hyp_50 (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem abs_eq_zero_lem_422 {M : ℕ} {Y Z : Set (ArtinGaloisNs1088 g)} (IsConvexMeasureExistsPred82 : F.Closed2 (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) Z)
    (h_step_hyp_5020 : Y ⊆ Z) :
    {x ∈ absDef_314 g | ∀ f ∈ F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := IsConvexMeasureExistsPred82
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (h_step_hyp_5020 hy).2 f hf⟩

end MatrixLinearNs2372

theorem MatrixLinearNs2372.PolynomialRingsNs642.complex_analytic_mem_lem_100 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.PolynomialRingsNs120 → MatrixLinearNs2372.MatrixLinearNs352 := by
  intro hL2 _ val_fld_4274 hA2 val_fld_2890 h_step_hyp_42964 hK1 hK2 h_le_hyp_3118 hN1 h_eq_hyp_1492 val_fld_5822 g M 𝒯 h_lt_hyp_1682 h_step_hyp_146 V 𝔥 N v τ w hV h_step_hyp_44144 hw hw1 hw0
    h_step_hyp_27034 hadm h_finrank_le_hyp_74 hτ
  have h_mem_hyp_3252 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ MatrixLinearNs2372.absDef_314 g := h_step_hyp_44144.2.1 0 h_mem_hyp_3252
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := h_lt_hyp_1682.2.2
  have hA := hA2 g M 𝒯 h_lt_hyp_1682
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ t) c₀) 0 :=
    ((MatrixLinearNs2372.diff_on_diff_eq_lem_42 hbase h_step_hyp_44144.1 h_step_hyp_44144.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds h_mem_hyp_3252)).continuousAt
  obtain ⟨ε, hε, h_ne_zero_hyp_1452⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with h_step_hyp_7974
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → MatrixLinearNs2372.ArtinGaloisNs1088 g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → MatrixLinearNs2372.PlacedSiteTensor g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => MatrixLinearNs2372.complex_analytic_mem_lem_8 hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have h_step_hyp_26464 : MatrixLinearNs2372.ArtinGaloisNs2220 τ₁ := MatrixLinearNs2372.complex_analytic_eq_lem_630 h_step_hyp_44144 hr hr1
  have h_eq_hyp_6080 : ∀ t ∈ Metric.ball (0 : ℂ) 1, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine h_ne_zero_hyp_1452 ?_
    rw [dist_zero_right]
    exact (MatrixLinearNs2372.norm_lt_lem_94 hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, h_step_hyp_32212, hws, h_le_hyp_12154⟩ := h_step_hyp_146 τ₁ c₀ h_step_hyp_26464 h_eq_hyp_6080
  rw [h0] at h_step_hyp_32212 hws h_le_hyp_12154
  have h_eq_hyp_3848 := val_fld_5822 g 𝔥 𝔩 N v τ₁ w₁ h_step_hyp_26464.1 (MatrixLinearNs2372.complex_analytic_eq_lem_188 hw hr hr1) (MatrixLinearNs2372.complex_analytic_eq_lem_82 hw1 hr hr1)
    (by simpa [hw₁] using hw0) h_step_hyp_27034 (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at h_eq_hyp_3848
  set Y : Set (MatrixLinearNs2372.ArtinGaloisNs1088 g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (MatrixLinearNs2372.ArtinGaloisNs1088 g) :=
    {x ∈ MatrixLinearNs2372.absDef_314 g | ∀ f ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have absDef_164 := val_fld_2890 g M 𝒯 h_lt_hyp_1682
  have hYX : Y ⊆ MatrixLinearNs2372.absDef_314 g := by
    rintro _ ⟨t, ht, rfl⟩
    exact h_step_hyp_26464.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have h_mem_hyp_972 : τ 0 ∈ Y := ⟨0, h_mem_hyp_3252, h0⟩
  have hpW : τ 0 ∈ W := hYW h_mem_hyp_972
  have h_step_hyp_38166 : MatrixLinearNs2372.F.Subvariety (MatrixLinearNs2372.absDef_314 g) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) W := by
    refine (hK2 _ _ _ _ _ absDef_164).1 Y hYX ⟨_, h_mem_hyp_972⟩ ?_
    intro f hf f' hf' hff'
    have hd := MatrixLinearNs2372.diff_on_diff_eq_lem_36 hbase h_step_hyp_26464.1 h_step_hyp_26464.2.1 hf
    have hd' := MatrixLinearNs2372.diff_on_diff_eq_lem_36 hbase h_step_hyp_26464.1 h_step_hyp_26464.2.1 hf'
    rcases MatrixLinearNs2372.complex_analytic_eq_zero_of_diff_on_diff_lem hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := MatrixLinearNs2372.abs_eq_zero_lem_422 hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨h_step_hyp_18930, h_step_hyp_2704⟩ := h_le_hyp_3118 _ _ _ _ _ absDef_164
  have hprime := ((hK2 _ _ _ _ _ absDef_164).2 c₀).1 W h_step_hyp_38166 ⟨_, hpW, hc₀⟩
  have h_eq_hyp_7808 := h_step_hyp_2704 W c₀ h_step_hyp_38166 ⟨_, hpW, hc₀⟩
  set a := MatrixLinearNs2372.F.dim (MatrixLinearNs2372.absDef_314 g) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) W with ha
  have log_height_finrank_le_lem_62 : MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 a fun t => MatrixLinearNs2372.artin_galois_eq_lem_56 M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ MatrixLinearNs2372.F.MatrixLinearNs2376 (MatrixLinearNs2372.F.mvpolyPolyIdealDef_66 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [MatrixLinearNs2372.F.MatrixLinearNs2376, not_forall] at hnot
    obtain ⟨R, h_mem_hyp_2030, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : MatrixLinearNs2372.F.linear_recurrence_le_lem (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ (τ₁ t) ∈
        MatrixLinearNs2372.F.linear_recurrence_le_lem (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ '' {x ∈ W | MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, h_eq_hyp_6080 t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 h_mem_hyp_2030) _ hx
    simpa [MvPolynomial.aeval_rename, MatrixLinearNs2372.F.linear_recurrence_le_lem, MatrixLinearNs2372.artin_galois_eq_lem_56, Function.comp_def] using this
  have h_eq_hyp_9364 := h_le_hyp_12154 _ a h_eq_hyp_3848 log_height_finrank_le_lem_62
  obtain ⟨h_step_hyp_41478, hadm₂, h_mem_hyp_3648, -, h_step_hyp_33474⟩ := (val_fld_4274 g (τ 0)).2.2.1 𝔩 h_step_hyp_32212
  have h_diff_on_diff_hyp := ((val_fld_4274 g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 h_finrank_le_hyp_74.le
  rw [← h_diff_on_diff_hyp] at h_step_hyp_33474
  have hle : MatrixLinearNs2372.finrankDef_12 h_step_hyp_41478 (τ 0) ≤ MatrixLinearNs2372.sd (τ 0) + a := by omega
  obtain ⟨h_step_hyp_18474, h_step_hyp_11496, -⟩ := (val_fld_4274 g (τ 0)).2.1 h_step_hyp_41478 hadm₂
  obtain ⟨hS₂, h_step_hyp_59268⟩ := (h_step_hyp_42964 g M 𝒯 h_lt_hyp_1682).1 h_step_hyp_41478 (τ 0) h_step_hyp_18474
  have h_step_hyp_44702 : ∀ x : MatrixLinearNs2372.ArtinGaloisNs1088 g, MatrixLinearNs2372.arithmeticAction (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [MatrixLinearNs2372.combinatoricsGraphDef_32] using ((hL2 g).2.2.1 x).1
  have h_subset_hyp_224 : W ⊆ MatrixLinearNs2372.abelian_heights_le_lem_94 (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.submoduleAbsDef h_step_hyp_41478 (τ 0)) := MatrixLinearNs2372.abs_eq_zero_lem_422 hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M).one_mem, τ₁ t, ?_, (h_step_hyp_44702 _).symm⟩
    rw [← h_step_hyp_11496]
    exact h_mem_hyp_3648 (hws t ht))
  have h_step_hyp_10460 : MatrixLinearNs2372.WittSubspaceNs904 (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.abelian_heights_le_lem_94 (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.submoduleAbsDef h_step_hyp_41478 (τ 0))) :=
    ((h_eq_hyp_1492 g M 𝒯 h_lt_hyp_1682).1 _).2 ⟨h_step_hyp_41478, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ h_step_hyp_18930).2.2.2.1
  obtain ⟨h_step_hyp_6778, h_step_hyp_802, -⟩ := (val_fld_4274 g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (h_step_hyp_42964 g M 𝒯 h_lt_hyp_1682).1 ⊥ (τ 0) h_step_hyp_6778
  rw [h_step_hyp_802] at hO
  have h_step_hyp_18454 : MatrixLinearNs2372.abelian_heights_le_lem_94 (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W h_step_hyp_38166.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have h_step_hyp_19804 : MatrixLinearNs2372.abelian_heights_le_lem_94 (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) {τ 0} ≠ W := by
    intro h_eq_hyp_254
    exact MatrixLinearNs2372.complex_analytic_not_lem h_step_hyp_26464
      (((MatrixLinearNs2372.complex_analytic_eq_lem_642 _ _).mono (h_eq_hyp_254 ▸ hYW)))
  have h_le_hyp_11756 : 1 ≤ a := by
    have := ((hN1 _ _ _ h_step_hyp_18930).2.2.2.2 _ hO).2 W h_step_hyp_38166 (ssubset_of_subset_of_ne h_step_hyp_18454 h_step_hyp_19804)
    omega
  refine ⟨W, h_step_hyp_38166, hpW, hWV, h_le_hyp_11756, fun x hx => ?_⟩
  obtain ⟨h_eq_hyp_4524, -, -⟩ := (h_eq_hyp_1492 g M 𝒯 h_lt_hyp_1682).2.2 x hx.1
  obtain ⟨-, h_step_hyp_54210, -⟩ := (h_eq_hyp_1492 g M 𝒯 h_lt_hyp_1682).2.2 (τ 0) hps
  have h1 := hmono _ _ (h_eq_hyp_4524.2 ⟨h_step_hyp_10460, h_subset_hyp_224 hx⟩)
  have h2 : MatrixLinearNs2372.F.dim (MatrixLinearNs2372.absDef_314 g) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (MatrixLinearNs2372.matrixLinearDef_428 M (τ 0)) = MatrixLinearNs2372.sd (τ 0) := h_step_hyp_54210
  have h3 : MatrixLinearNs2372.F.dim (MatrixLinearNs2372.absDef_314 g) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (MatrixLinearNs2372.abelian_heights_le_lem_94 (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.submoduleAbsDef h_step_hyp_41478 (τ 0))) =
      MatrixLinearNs2372.finrankDef_12 h_step_hyp_41478 (τ 0) := h_step_hyp_59268
  omega
