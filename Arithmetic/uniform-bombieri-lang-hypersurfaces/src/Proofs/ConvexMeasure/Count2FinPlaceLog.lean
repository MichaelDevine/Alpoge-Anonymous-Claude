import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs126

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
theorem fin_place_log_sum_exists_lem_2 (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass_2 g ≤ U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

omit [TopologicalSpace X] in
theorem core_arithmetic_eq_lem_23912 (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.mass_2 g = U.mass_2 g' :=
  le_antisymm (fin_place_log_sum_exists_lem_2 U fun x hx => (h x hx).le) (fin_place_log_sum_exists_lem_2 U fun x hx => (h x hx).ge)

theorem schemes_curves_prop_of_matrix_lem_10 (U : MatrixLinearNs626 X n) {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (f * g) :=
  fun O σ hσ => by
    show DifferentiableOn ℂ (fun y => f (σ y) * g (σ y)) O
    exact (hf O σ hσ).mul (hg O σ hσ)

def H (U : MatrixLinearNs626 X n) : Submodule ℂ (X → ℂ) where
  carrier := {g | U.ComplexAnalyticNs154 g ∧ ∀ x ∉ U.Ω, g x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => f (σ y) + g (σ y)) O
      exact (hf.1 O σ hσ).add (hg.1 O σ hσ),
    fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun O σ _ => by
      show DifferentiableOn ℂ (fun _ => (0 : ℂ)) O
      exact differentiableOn_const 0,
    fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => c • f (σ y)) O
      exact (hf.1 O σ hσ).const_smul c,
    fun x hx => by simp [hf.2 x hx]⟩

theorem exp_norm_iff_lem_2 {U : MatrixLinearNs626 X n} {g : X → ℂ} : g ∈ H U ↔ U.ComplexAnalyticNs154 g ∧ ∀ x ∉ U.Ω, g x = 0 := Iff.rfl

theorem norm_eq_lem_108 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end ConvexMeasureNs126


theorem ConvexMeasureNs126 : IsMatrixLinearEqPred106 := by
  classical
  have fin_place_log_sum_exists_lem_2 := @Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.fin_place_log_sum_exists_lem_2
  have core_arithmetic_eq_lem_23912 := @Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.core_arithmetic_eq_lem_23912
  have schemes_curves_prop_of_matrix_lem_10 := @Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.schemes_curves_prop_of_matrix_lem_10
  have exp_norm_iff_lem_2 := @Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.exp_norm_iff_lem_2
  have norm_eq_lem_108 := Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.norm_eq_lem_108
  unfold IsMatrixLinearEqPred106 IsConvexMeasureLePred2
  intro l sat n X _ U φ B hV hφ hB
  obtain ⟨hs, hconn⟩ := hV
  have hBt : U.ConvexMeasureAlgebraNs B := Submodule.subset_span hB
  obtain ⟨r, W, h_step_hyp_14784, hW⟩ := hB
  have SL := l.deriv_sum_eq_of_analytic_lem n X U hs
  have IsExpNormAbsExistsPred2 := l.mass n X U hs
  have MatrixLinearNs1232 := l.val_fld_2340 n X U hs
  have h_eq_hyp_2242 := l.matrix_linear_prop_of_norm_lem_16 n X U hs
  have hcont : ∀ f, U.ComplexAnalyticNs154 f → ContinuousOn f U.Ω := SL.2.2.2.2.2.1
  have htc : ∀ ψ, U.ConvexMeasureAlgebraNs ψ → ContinuousOn ψ U.Ω := fun ψ h => (h_eq_hyp_2242.2.2.2.2.2.2.2.2 ψ h).1
  have h_eq_hyp_1204 : ∀ c : ℝ, U.ConvexMeasureAlgebraNs (φ + c • B) := fun c =>
    Submodule.add_mem _ hφ (Submodule.smul_mem _ c hBt)
  have h_mem_hyp_2074 : ∀ ψ, U.ConvexMeasureAlgebraNs ψ → (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 ψ) : Set (X → ℂ)) = U.matrix_linear_eventually_lem_2 ψ := by
    intro ψ hψ
    exact IsExpNormAbsExistsPred2.2.1 (fun x => ENNReal.ofReal (Real.exp (-ψ x)))
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (htc ψ hψ).neg))
  have h_le_hyp_9018 : ∀ x i, ‖W i x‖ ^ 2 ≤ cont_measurable_norm_eq_lem W x := by
    intro x i
    simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
    exact Finset.single_le_sum (f := fun j => ‖W j x‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h_nonempty_hyp_16 : ∀ x ∈ U.Ω, ∃ i, W i x ≠ 0 := by
    intro x hx
    by_contra hc
    push Not at hc
    have := (hW x hx).1
    simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, hc] at this
  have matrix_linear_eq_lem_5150 : ∀ ψ ψ' : X → ℝ, (∀ x ∈ U.Ω, ψ' x = ψ x + B x) → ∀ x ∈ U.Ω,
      Real.exp (-ψ' x) = Real.exp (-ψ x) / cont_measurable_norm_eq_lem W x := by
    intro ψ ψ' hψ x hx
    rw [← Real.exp_log (hW x hx).1, ← (hW x hx).2, ← Real.exp_sub, hψ x hx]
    congr 1
    ring
  have h_step_hyp_2344 : ∀ (ψ ψ' : X → ℝ) (i : Fin r) (f : X → ℂ), (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      f ∈ U.matrix_linear_eventually_lem_2 ψ → W i * f ∈ U.matrix_linear_eventually_lem_2 ψ' := by
    intro ψ ψ' i f hψ hf
    refine ⟨schemes_curves_prop_of_matrix_lem_10 U (h_step_hyp_14784 i).1 hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (fin_place_log_sum_exists_lem_2 U fun x hx => ?_) hf.2.2
    show ‖(W i * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) ≤
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
    rw [norm_eq_lem_108, norm_eq_lem_108]
    apply ENNReal.ofReal_le_ofReal
    have hs := (hW x hx).1
    rw [matrix_linear_eq_lem_5150 ψ ψ' hψ x hx, Pi.mul_apply, norm_mul, mul_pow]
    have h1 := h_le_hyp_9018 x i
    have h2 : 0 ≤ ‖f x‖ ^ 2 * Real.exp (-ψ x) := by positivity
    calc ‖W i x‖ ^ 2 * ‖f x‖ ^ 2 * (Real.exp (-ψ x) / cont_measurable_norm_eq_lem W x)
        = ‖W i x‖ ^ 2 / cont_measurable_norm_eq_lem W x * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by ring
      _ ≤ 1 * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by
          gcongr
          rw [div_le_one hs]
          exact h1
      _ = ‖f x‖ ^ 2 * Real.exp (-ψ x) := one_mul _
  have hsum : ∀ (f : Fin r → X → ℂ) (ψ : X → ℝ), (∀ i, ContinuousOn (f i) U.Ω) →
      ContinuousOn ψ U.Ω →
      U.mass_2 (fun x => ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) =
        ∑ i, U.mass_2 (fun x => ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
    intro f ψ hf hψ
    let _ : MeasurableSpace U.Ω := borel U.Ω
    have _ : BorelSpace U.Ω := ⟨rfl⟩
    obtain ⟨μ, -, -, hμ⟩ := IsExpNormAbsExistsPred2.1.2.2.2
    have hm : ∀ i, Measurable (U.Ω.domRestrict fun x =>
        ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
      intro i
      have h1 : Measurable (U.Ω.domRestrict (f i)) := (hf i).domRestrict.measurable
      have h2 : Measurable (U.Ω.domRestrict ψ) := hψ.domRestrict.measurable
      exact (h1.enorm.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.neg))
    have hms : Measurable (U.Ω.domRestrict fun x =>
        ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) :=
      Finset.measurable_sum _ fun i _ => hm i
    rw [(hμ _ hms).2]
    simp_rw [fun i => (hμ _ (hm i)).2]
    exact lintegral_finsetSum _ fun i _ => hm i
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  obtain ⟨j, hj⟩ := h_nonempty_hyp_16 x0 hx0
  have coreArithmeticDef_2274 : ∀ f : X → ℂ, ContinuousOn f U.Ω → (∀ x ∈ U.Ω, W j x * f x = 0) →
      ∀ x ∈ U.Ω, f x = 0 := by
    intro f hf h0 x hx
    have polynomial_rings_eq_lem_148 := (SL.2.2.2.2.2.2.1 hconn.isPreconnected (W j) (h_step_hyp_14784 j).1 ⟨x0, hx0, hj⟩).1
    exact Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℂ)) (s := {x ∈ U.Ω | W j x ≠ 0})
      (fun y hy => (mul_eq_zero.1 (h0 y hy.1)).resolve_left hy.2) hf continuousOn_const
      (fun y hy => hy.1) polynomial_rings_eq_lem_148 hx
  have hinj : ∀ ψ (y : X → ℂ), y ∈ U.matrix_linear_eventually_lem_2 ψ → W j * y = 0 → y = 0 := by
    intro ψ y hy h0
    funext x
    by_cases hx : x ∈ U.Ω
    · exact coreArithmeticDef_2274 y (hcont y hy.1) (fun z _ => congrFun h0 z) x hx
    · exact hy.2.1 x hx
  have h_exists_hyp_278 : ∀ ψ ψ' : X → ℝ, U.ConvexMeasureAlgebraNs ψ' → (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      ∀ g ∈ Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.H U,
      (∀ i, ∃ h ∈ U.matrix_linear_eventually_lem_2 ψ', W j * h = W i * g) → ∃ u ∈ U.matrix_linear_eventually_lem_2 ψ, W j * u = g := by
    intro ψ ψ' hψ' hψ g hg hex
    choose h hh h_tendsto_hyp_68 using hex
    have h_step_hyp_42952 : ∀ i, ContinuousOn (W i) U.Ω := fun i => hcont _ (h_step_hyp_14784 i).1
    have hch : ∀ i, ContinuousOn (h i) U.Ω := fun i => hcont _ (hh i).1
    have hcomm : ∀ i k, ∀ x ∈ U.Ω, W k x * h i x = W i x * h k x := by
      intro i k
      have := coreArithmeticDef_2274 (fun x => W k x * h i x - W i x * h k x)
        (((h_step_hyp_42952 k).mul (hch i)).sub ((h_step_hyp_42952 i).mul (hch k))) (fun x hx => by
          have e1 := congrFun (h_tendsto_hyp_68 i) x
          have e2 := congrFun (h_tendsto_hyp_68 k) x
          simp only [Pi.mul_apply] at e1 e2
          linear_combination (W k x) * e1 - (W i x) * e2)
      intro x hx
      exact sub_eq_zero.1 (this x hx)
    let u : X → ℂ := fun x =>
      if x ∈ U.Ω then (∑ i, (starRingEnd ℂ) (W i x) * h i x) / ((cont_measurable_norm_eq_lem W x : ℝ) : ℂ) else 0
    have h_mem_hyp_3224 : ∀ i, ∀ x ∈ U.Ω, u x * W i x = h i x := by
      intro i x hx
      have hs : ((cont_measurable_norm_eq_lem W x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hW x hx).1.ne'
      have hsq : ((cont_measurable_norm_eq_lem W x : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (W k x) * W k x := by
        simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, Complex.conj_mul']
        push_cast
        rfl
      simp only [u, hx, ite_true]
      rw [div_mul_eq_mul_div, div_eq_iff hs, Finset.sum_mul, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(starRingEnd ℂ) (W k x)) * hcomm i k x hx
    have hbu : W j * u = g := by
      funext x
      by_cases hx : x ∈ U.Ω
      · obtain ⟨i, hi⟩ := h_nonempty_hyp_16 x hx
        have e := congrFun (h_tendsto_hyp_68 i) x
        simp only [Pi.mul_apply] at e ⊢
        apply mul_left_cancel₀ hi
        rw [← e, ← h_mem_hyp_3224 i x hx]
        ring
      · simp [u, hx, (exp_norm_iff_lem_2.1 hg).2 x hx]
    have h_step_hyp_59684 : U.ComplexAnalyticNs154 u := by
      intro O σ hσ ξ hξ
      have hO := hσ.1.mem_nhds hξ
      obtain ⟨i, hi⟩ := h_nonempty_hyp_16 (σ ξ) (hσ.2.2 ξ hξ).1
      have h_nat_deg_eq_hyp := ((h_step_hyp_14784 i).1 O σ hσ).differentiableAt hO
      have h_nat_deg_le_hyp_12 := ((hh i).1 O σ hσ).differentiableAt hO
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ζ in 𝓝 ξ, (u ∘ σ) ζ = h i (σ ζ) * (W i (σ ζ))⁻¹ := by
        filter_upwards [hO, h_nat_deg_eq_hyp.continuousAt.eventually_ne hi] with ζ hζ coeff_ne_zero_of_val_lem
        have hne' : W i (σ ζ) ≠ 0 := coeff_ne_zero_of_val_lem
        show u (σ ζ) = h i (σ ζ) * (W i (σ ζ))⁻¹
        rw [← div_eq_mul_inv, eq_div_iff hne', h_mem_hyp_3224 i _ (hσ.2.2 ζ hζ).1]
      exact ((h_nat_deg_le_hyp_12.mul (h_nat_deg_eq_hyp.inv hi)).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12).differentiableWithinAt
    have matrix_linear_exists_lem_288 : ∀ x ∈ U.Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) =
        ∑ i, ‖h i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) := by
      intro x hx
      simp only [norm_eq_lem_108]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [matrix_linear_eq_lem_5150 ψ ψ' hψ x hx]
      have hs := (hW x hx).1
      have e : ∑ i, ‖h i x‖ ^ 2 = ‖u x‖ ^ 2 * cont_measurable_norm_eq_lem W x := by
        simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h_mem_hyp_3224 i x hx, norm_mul, mul_pow]
      rw [← Finset.sum_mul, e]
      field_simp
    refine ⟨u, ⟨h_step_hyp_59684, fun x hx => by simp [u, hx], ?_⟩, hbu⟩
    exact ((core_arithmetic_eq_lem_23912 U matrix_linear_exists_lem_288).trans (hsum h ψ' hch (htc ψ' hψ'))).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hh i).2.2)
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : ℕ → Submodule ℂ (X → ℂ), ∀ m, E m = LinearMap.range
      (LinearMap.mulLeft ℂ (W j) ∘ₗ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ + ((m : ℝ) - 1) • B))).subtype) :=
    ⟨_, fun _ => rfl⟩
  have h_mem_hyp_2436 : ∀ m x, x ∈ E m ↔ ∃ y ∈ U.matrix_linear_eventually_lem_2 (φ + ((m : ℝ) - 1) • B), W j * y = x := by
    intro m x
    rw [h_step_hyp_46612, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.1, ?_, rfl⟩
      have := y.2
      rwa [← SetLike.mem_coe, h_mem_hyp_2074 _ (h_eq_hyp_1204 _)] at this
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩
  obtain ⟨P, e, hP, -, h_eq_hyp_998⟩ := sat (X → ℂ) (Fin r) W (Arithmetic2.MilnorWood.Count2.ConvexMeasureNs126.H U)
    (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ)) E
    (fun i g hg => exp_norm_iff_lem_2.2 ⟨schemes_curves_prop_of_matrix_lem_10 U (h_step_hyp_14784 i).1 (exp_norm_iff_lem_2.1 hg).1,
      fun x hx => by simp [(exp_norm_iff_lem_2.1 hg).2 x hx]⟩)
    (by
      intro m i g hg
      rw [h_mem_hyp_2436] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨W i * y, h_step_hyp_2344 _ _ i y (fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) hy, by ring⟩)
    (by
      intro m g hg h_nat_deg_le_hyp_114
      rw [h_mem_hyp_2436]
      exact h_exists_hyp_278 _ (φ + (((m + 1 : ℕ) : ℝ) - 1) • B) (h_eq_hyp_1204 _)
        (fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) g hg
        (fun i => (h_mem_hyp_2436 _ _).1 (h_nat_deg_le_hyp_114 i)))
    (Submodule.span_le.2 fun f hf => exp_norm_iff_lem_2.2 ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (MatrixLinearNs1232.2 φ hφ).1)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, MvPolynomial.eval w P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by simp [hc x])
  have det_exists_lem_30 := h_eq_hyp_998 w hw
  have hw1 : φ + (((1 : ℕ) : ℝ) - 1) • B = φ := by simp
  have hw0 : φ + (((0 : ℕ) : ℝ) - 1) • B = φ - B := by
    rw [Nat.cast_zero, zero_sub, neg_one_smul, ← sub_eq_add_neg]
  have h_step_hyp_4658 : FiniteDimensional ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ)) := (MatrixLinearNs1232.2 φ hφ).1
  have h_finite_hyp_36 : FiniteDimensional ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ + B))) :=
    (MatrixLinearNs1232.2 _ (Submodule.add_mem _ hφ hBt)).1
  have h_finite_hyp_100 : FiniteDimensional ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ + (((0 : ℕ) : ℝ) - 1) • B))) :=
    (MatrixLinearNs1232.2 _ (h_eq_hyp_1204 _)).1
  have h_finite_hyp_56 : FiniteDimensional ℂ (E 0) := by
    rw [h_step_hyp_46612 0]; infer_instance
  let b' : X → ℂ := ∑ i, w i • W i
  have h_submodule_mem_hyp_48 : ∀ v ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ), b' * v ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ + B)) := by
    intro v core_arithmetic_eq_lem_15176
    rw [← SetLike.mem_coe, h_mem_hyp_2074 _ hφ] at core_arithmetic_eq_lem_15176
    simp only [b', Finset.sum_mul, smul_mul_assoc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h_step_hyp_2344 φ (φ + B) i v (fun x _ => rfl) core_arithmetic_eq_lem_15176))
  let V := Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ)
  let Y := Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ + B))
  let T : V →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ LinearMap.mulLeft ℂ b' ∘ₗ V.subtype
  let IsPolynomialRingsEqPred130 : Y →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ Y.subtype
  have linear_recurrence_eq_lem_486 := LinearMap.finrank_range_add_finrank_ker T
  have linear_recurrence_eq_lem_500 := LinearMap.finrank_range_add_finrank_ker IsPolynomialRingsEqPred130
  have hTY : LinearMap.range T ≤ LinearMap.range IsPolynomialRingsEqPred130 := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    exact LinearMap.mem_range.2 ⟨⟨b' * v, h_submodule_mem_hyp_48 v.1 v.2⟩, rfl⟩
  have linear_recurrence_eq_lem_320 : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range IsPolynomialRingsEqPred130) :=
    LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hTY)
      (Submodule.inclusion_injective hTY)
  have h_step_hyp_38218 : ∀ v : LinearMap.ker T, ((v : V) : X → ℂ) ∈ E 0 := by
    intro v
    have core_arithmetic_eq_lem_15176 : (Submodule.Quotient.mk (b' * ((v : V) : X → ℂ)) : (X → ℂ) ⧸ E 1) = 0 :=
      LinearMap.mem_ker.1 v.2
    exact det_exists_lem_30 _ (v : V).2 ((Submodule.Quotient.mk_eq_zero _).1 core_arithmetic_eq_lem_15176)
  let ideal_zmod_eventually_lem : LinearMap.ker T →ₗ[ℂ] E 0 :=
    LinearMap.codRestrict (E 0) (V.subtype ∘ₗ (LinearMap.ker T).subtype) h_step_hyp_38218
  have linear_recurrence_eq_lem_844 : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (E 0) :=
    LinearMap.finrank_le_finrank_of_injective (f := ideal_zmod_eventually_lem) (by
      intro a a' h
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))
  have linear_recurrence_eq_lem_372 : Module.finrank ℂ (E 0) ≤ Module.finrank ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ - B))) := by
    rw [h_step_hyp_46612 0]
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [hw0]
  have h_mem_hyp_3634 : ∀ e ∈ E 1, e ∈ Y := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (h_mem_hyp_2436 1 e).1 he
    rw [hw1] at hy
    exact Submodule.subset_span (h_step_hyp_2344 φ (φ + B) j y (fun x _ => rfl) hy)
  let mvpolyPolyDef_950 : E 1 →ₗ[ℂ] LinearMap.ker IsPolynomialRingsEqPred130 :=
    LinearMap.codRestrict (LinearMap.ker IsPolynomialRingsEqPred130)
      (LinearMap.codRestrict Y (E 1).subtype (fun e => h_mem_hyp_3634 e.1 e.2))
      (fun e => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 e.2)
  have core_arithmetic_le_of_matrix_zmod_lem : Module.finrank ℂ (E 1) ≤ Module.finrank ℂ (LinearMap.ker IsPolynomialRingsEqPred130) :=
    LinearMap.finrank_le_finrank_of_injective (f := mvpolyPolyDef_950) (by
      intro a a' h
      apply Subtype.ext
      have := congrArg (fun z : LinearMap.ker IsPolynomialRingsEqPred130 => ((z : Y) : X → ℂ)) h
      exact this)
  have core_arithmetic_eq_lem_21820 : Module.finrank ℂ (E 1) = Module.finrank ℂ V := by
    rw [h_step_hyp_46612 1, LinearMap.finrank_range_of_inj]
    · rw [hw1]
    · intro a a' h
      have hm : ((a - a' : _) : X → ℂ) ∈ U.matrix_linear_eventually_lem_2 (φ + (((1 : ℕ) : ℝ) - 1) • B) := by
        have := (a - a').2
        rwa [← SetLike.mem_coe, h_mem_hyp_2074 _ (h_eq_hyp_1204 _)] at this
      have h' : W j * ((a - a' : _) : X → ℂ) = 0 := by
        rw [Submodule.coe_sub, mul_sub]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (Subtype.ext (hinj _ _ hm h'))
  show 2 * Module.finrank ℂ V ≤
    Module.finrank ℂ Y + Module.finrank ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (φ - B)))
  omega

end Arithmetic2.MilnorWood.Count2
