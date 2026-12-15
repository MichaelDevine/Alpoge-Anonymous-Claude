import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs162

theorem matrix_linear_le_lem_548 {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (h_step_hyp_61992 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : IsLogNormAbsEventuallyPred σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have diff_on_diff_exists_lem_8 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, det_eq_lem_132, h_le_hyp_13608⟩ :=
    ((diff_on_diff_exists_lem_8.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and h_step_hyp_61992)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp det_eq_lem_132).2
  have h3 := hK _ h_le_hyp_13608
  nlinarith

theorem matrix_linear_prop_lem_488 {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : IsLogNormAbsEventuallyPred σ κ a)
    (hθ : IsLogNormAbsEventuallyPred σ θ t) : IsLogNormAbsEventuallyPred σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 det_eq_lem_132
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem matrix_linear_le_lem_1018 (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end MatrixLinearNs162

theorem MatrixLinearNs162 : IsMatrixLinearEqPred1642 := by
  intro l h_step_hyp_11146 h_step_hyp_22614 X _ C κ θ ε hC hκ hθ h_ne_zero_hyp_2022 hε h_sum_hyp_258
  obtain ⟨k, β, e, σ, r, hE⟩ := l.coreArithmeticDef_324 X C hC
  obtain ⟨hr, -, h_lt_hyp_2190, -⟩ := id hE
  obtain ⟨-, -, hInt, -, h_step_hyp_31798, -, -⟩ := l.val_fld_3106 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, h_step_hyp_4058, -, -, h_step_hyp_29390⟩ := l.matrix_linear_prop_of_norm_lem_16 1 X C hC
  obtain ⟨h_eq_hyp_868, -, -, -, h_step_hyp_48946⟩ := l.degree X C hC
  have core_arithmetic_prop_of_prime_lem_8 : ∀ φ, C.MatrixLinearNs48 φ → C.ConvexMeasureAlgebraNs φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_eq_hyp_3782 := (h_step_hyp_29390 κ (core_arithmetic_prop_of_prime_lem_8 κ hκ)).1
  have h_coeff_hyp_84 := (h_step_hyp_29390 θ (core_arithmetic_prop_of_prime_lem_8 θ hθ)).1
  choose h_step_hyp_2278 h_le_hyp_11084 using fun i => hInt κ i hκ
  choose h_step_hyp_30770 h_le_hyp_5112 using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := h_eq_hyp_3782.sub (continuousOn_const.mul h_coeff_hyp_84)
  have h_step_hyp_30152 := (h_step_hyp_11146 X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (h_step_hyp_2278 i : ℝ) - ε * h_step_hyp_30770 i)
    (fun i => MatrixLinearNs162.matrix_linear_prop_lem_488 _ _ _ _ _ _ (h_le_hyp_11084 i) (h_le_hyp_5112 i))
  have hlt := h_step_hyp_30152.mp h_sum_hyp_258
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := h_ne_zero_hyp_2022
  have h_step_hyp_34214 : ∀ i, h_step_hyp_30770 i ≤ 0 := by
    intro i
    have core_arithmetic_prop_lem_2620 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (h_lt_hyp_2190 i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 det_eq_lem_132
      have hs : s ∈ IsNormAbsNeZeroPred2 (e i) r := by
        exact ⟨hs1, det_eq_lem_132⟩
      exact ((h_lt_hyp_2190 i).2.2.2 s hs).1
    have := MatrixLinearNs162.matrix_linear_le_lem_548 C.Ω (σ i) θ (h_step_hyp_30770 i) K core_arithmetic_prop_lem_2620 (fun x hx => hK x hx) (h_le_hyp_5112 i)
    exact_mod_cast this
  have core_arithmetic_exists_lem_630 : ∀ i, (1 + ε) * (h_step_hyp_30770 i : ℝ) ≤ h_step_hyp_2278 i + matrixLinearDef_1244 (β i) (e i) := fun i =>
    MatrixLinearNs162.matrix_linear_le_lem_1018 _ _ _ ε (h_step_hyp_34214 i) (hlt i)
  have val_fld_2694 : C.degree_2 κ = -∑ i, (h_step_hyp_2278 i : ℝ) :=
    h_eq_hyp_868 _ _ (h_step_hyp_31798 κ (fun i => (h_step_hyp_2278 i : ℝ)) h_eq_hyp_3782 h_le_hyp_11084)
  have prop_fld_2294 : C.degree_2 θ = -∑ i, (h_step_hyp_30770 i : ℝ) :=
    h_eq_hyp_868 _ _ (h_step_hyp_31798 θ (fun i => (h_step_hyp_30770 i : ℝ)) h_coeff_hyp_84 h_le_hyp_5112)
  have hg := h_step_hyp_22614 X C k β e σ r 0 1 hC hE h_step_hyp_4058 le_rfl
  have d0 : C.degree_2 0 = 0 := by
    have := (h_step_hyp_48946 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => core_arithmetic_exists_lem_630 i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold MatrixLinearNs626.genus
  rw [val_fld_2694, prop_fld_2294]
  push_cast
  linarith

end Arithmetic2.MilnorWood.Count2
