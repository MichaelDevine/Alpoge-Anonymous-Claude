import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core

private lemma abs_subset_lem_12 (β : Option ℂ) (e : ℕ) : MeromorphicAt (convexMeasureDef_864 β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [convexMeasureDef_864])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [convexMeasureDef_864])

private lemma matrix_linear_eventually_lem_134 (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), convexMeasureDef_864 β e s ≠ c := by
  have deriv_coeff_nat_deg_le_lem_6 : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have coeff_ne_zero_of_val_lem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have h_step_hyp_47216 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp deriv_coeff_nat_deg_le_lem_6).eventually (gt_mem_nhds (by positivity))
    filter_upwards [coeff_ne_zero_of_val_lem, h_step_hyp_47216] with s hs polynomial_rings_eq_of_mvpoly_poly_lem_560 h
    simp only [convexMeasureDef_864, Option.elim] at h
    have artin_galois_eq_lem_7136 : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero artin_galois_eq_lem_7136 h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [coeff_ne_zero_of_val_lem] with s hs h
      simp only [convexMeasureDef_864, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have h_step_hyp_47216 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp deriv_coeff_nat_deg_le_lem_6).eventually (gt_mem_nhds hpos)
      filter_upwards [h_step_hyp_47216] with s polynomial_rings_eq_of_mvpoly_poly_lem_560 h
      simp only [convexMeasureDef_864, Option.elim] at h
      rw [← h, add_sub_cancel_left] at polynomial_rings_eq_of_mvpoly_poly_lem_560
      exact lt_irrefl _ polynomial_rings_eq_of_mvpoly_poly_lem_560

private lemma matrix_linear_eventually_lem_80 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 det_eq_lem_132
  exact ⟨hs1, det_eq_lem_132⟩

private lemma matrix_linear_eq_lem_6210 {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : IsLogNormAbsEventuallyPred σ κ a)
    (hθ : IsLogNormAbsEventuallyPred σ θ t) : IsLogNormAbsEventuallyPred σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma matrix_linear_le_lem_2048 (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem matrix_linear_eq_lem_3048 : IsPolynomialRingsEqPred110 := by
  intro l matrix_linear_eq_lem_13958 X _ C κ θ m hC hκ hθ hm h_step_hyp_30152 h_sum_hyp_258
  obtain ⟨k, β, e, σ, r, hE⟩ := l.coreArithmeticDef_324 X C hC
  obtain ⟨hr, -, h_lt_hyp_2190, -⟩ := id hE
  obtain ⟨-, -, hInt, h_step_hyp_36928, h_step_hyp_31798, -, -⟩ := l.val_fld_3106 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, h_step_hyp_4058, -, -, h_step_hyp_29390⟩ := l.matrix_linear_prop_of_norm_lem_16 1 X C hC
  obtain ⟨h_eq_hyp_868, -, -, -, h_step_hyp_48946⟩ := l.degree X C hC
  have h_step_hyp_26780 : C.ConvexMeasureAlgebraNs κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_eq_hyp_3782 := (h_step_hyp_29390 κ h_step_hyp_26780).1
  have h_coeff_hyp_84 := (h_step_hyp_29390 θ hθ).1
  choose h_step_hyp_2278 h_le_hyp_11084 using fun i => hInt κ i hκ
  choose h_step_hyp_30770 h_le_hyp_5112 using fun i => h_step_hyp_36928 θ i hθ
  have core_arithmetic_prop_lem_2620 : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 (e i) r := fun i =>
    matrix_linear_eventually_lem_80 (h_lt_hyp_2190 i).1 hr
  have h_step_hyp_44144 : ∀ i, C.IsMvpolyPolyCoeffEqZeroPred2 (σ i) := by
    intro i
    have hopen : IsOpen (IsNormAbsNeZeroPred2 (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [core_arithmetic_prop_lem_2620 i] with s hs
      exact ⟨(h_lt_hyp_2190 i).2.2.1.continuousAt (hopen.mem_nhds hs), ((h_lt_hyp_2190 i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (abs_subset_lem_12 (β i) (e i)).congr ?_
      filter_upwards [core_arithmetic_prop_lem_2620 i] with s hs
      exact ((h_lt_hyp_2190 i).2.2.2 s hs).2.symm
  have h_eventually_hyp_156 : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [core_arithmetic_prop_lem_2620 i, matrix_linear_eventually_lem_134 (β i) (h_lt_hyp_2190 i).1 (ξ 0)] with s hs coeff_ne_zero_of_val_lem h
    exact coeff_ne_zero_of_val_lem (by rw [← ((h_lt_hyp_2190 i).2.2.2 s hs).2, h])
  have h_step_hyp_47760 : ∀ i, h_step_hyp_30770 i = 0 ∨ h_step_hyp_30770 i ≤ -m := fun i => h_step_hyp_30152 (σ i) (h_step_hyp_30770 i) (h_step_hyp_44144 i) (h_eventually_hyp_156 i) (h_le_hyp_5112 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := h_eq_hyp_3782.sub (h_coeff_hyp_84.div_const m)
  have hmo := (matrix_linear_eq_lem_13958.val_fld_614 X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (h_step_hyp_2278 i : ℝ) - h_step_hyp_30770 i / m) (fun i => matrix_linear_eq_lem_6210 (σ i) m (h_le_hyp_11084 i) (h_le_hyp_5112 i))
  have hlt := hmo.mp h_sum_hyp_258
  have core_arithmetic_exists_lem_630 : ∀ i, 2 * h_step_hyp_30770 i / m ≤ (h_step_hyp_2278 i : ℝ) + Count2.matrixLinearDef_1244 (β i) (e i) := fun i =>
    matrix_linear_le_lem_2048 _ _ hm (h_step_hyp_47760 i) (hlt i)
  have val_fld_2694 : C.degree_2 κ = -∑ i, (h_step_hyp_2278 i : ℝ) := h_eq_hyp_868 _ _ (h_step_hyp_31798 κ (fun i => (h_step_hyp_2278 i : ℝ)) h_eq_hyp_3782 h_le_hyp_11084)
  have prop_fld_2294 : C.degree_2 θ = -∑ i, h_step_hyp_30770 i := h_eq_hyp_868 _ _ (h_step_hyp_31798 θ h_step_hyp_30770 h_coeff_hyp_84 h_le_hyp_5112)
  have hg := matrix_linear_eq_lem_13958.core_arithmetic_eq_lem_3834 X C k β e σ r 0 1 hC hE h_step_hyp_4058 le_rfl
  have d0 : C.degree_2 0 = 0 := by
    have := (h_step_hyp_48946 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => core_arithmetic_exists_lem_630 i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold MatrixLinearNs626.genus
  rw [val_fld_2694, prop_fld_2294]
  push_cast
  have e2 : (2 * -∑ i, h_step_hyp_30770 i) / m = -((2 * ∑ i, h_step_hyp_30770 i) / m) := by ring
  rw [e2]
  linarith

end Arithmetic2.MilnorWood.Core
