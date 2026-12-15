import Proofs.PolynomialRings.MilnorWoodComp
import Proofs.MatrixLinear.MatrixLinearNs422CardEqSubmodule

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.Core.MatrixLinearNs1564
open Hyperbolic (Space2 matrixNormSumDef)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def matrixLinearDef_1128 (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma matrix_linear_eq_lem_670 (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    matrixLinearDef_1128 Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma matrix_linear_prop_of_cont_lem_6 (V : MatrixLinearNs626 Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (h_step_hyp_61992 : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (Space2 N)} {σ : Space2 N → Y}
    (h : V.IsDiffOnDiffMemPred O σ) : V.IsDiffOnDiffMemPred O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨h_step_hyp_61992 _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma submodule_eq_zero_lem_38 {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : MatrixLinearNs626 Y N) (Ω₀ : Set Y)

private lemma matrix_linear_prop_of_cont_lem_10 {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (h_step_hyp_61992 : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.ComplexAnalyticNs154 f) :
    (MatrixLinearNs626.mk Ω₀ V.p V.Δ).ComplexAnalyticNs154 (matrixLinearDef_1128 Ω₀ e f) := by
  intro O σ hσ
  have hs : V.IsDiffOnDiffMemPred O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨h_step_hyp_61992 _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, matrix_linear_eq_lem_670]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma matrix_linear_prop_lem_618 (polynomial_rings_eq_lem_148 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (MatrixLinearNs626.mk Ω₀ V.p V.Δ).ComplexAnalyticNs154 g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.ComplexAnalyticNs154 g := by
  obtain ⟨W, hW, h_eq_hyp_1750⟩ := isOpen_induced_iff.mp polynomial_rings_eq_lem_148.isOpen
  obtain ⟨W', hW', h_step_hyp_44124⟩ := isOpen_induced_iff.mp polynomial_rings_eq_lem_148.isClosed.isOpen_compl
  have coreArithmeticDef_1512 : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy h_step_hyp_4652 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := h_step_hyp_4652
    rw [h_eq_hyp_1750] at this
    exact this
  have h_mem_hyp : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy h_step_hyp_4652 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := h_step_hyp_4652
    rw [h_step_hyp_44124] at this
    exact this
  have IsPolynomialRingsLtPred158 : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← h_eq_hyp_1750] at this
    exact this
  have h_mem_hyp_1640 : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← h_step_hyp_44124] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, h_cont_hyp_160, h_step_hyp_47972⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have h_step_hyp_29690 : IsOpen (O ∩ σ ⁻¹' W) := h_cont_hyp_160.isOpen_inter_preimage hO hW
    have h_step_hyp_42484 : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, IsPolynomialRingsLtPred158 _ (h_step_hyp_47972 ξ hξ).1 h0⟩
    have hs : (MatrixLinearNs626.mk Ω₀ V.p V.Δ).IsDiffOnDiffMemPred (O ∩ σ ⁻¹' W) σ :=
      ⟨h_step_hyp_29690, h_cont_hyp_160.mono inter_subset_left, fun ζ hζ =>
        ⟨coreArithmeticDef_1512 _ (h_step_hyp_47972 ζ hζ.1).1 hζ.2, (h_step_hyp_47972 ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ h_step_hyp_42484).differentiableAt (h_step_hyp_29690.mem_nhds h_step_hyp_42484)).differentiableWithinAt
  · have h_step_hyp_32062 : IsOpen (O ∩ σ ⁻¹' W') := h_cont_hyp_160.isOpen_inter_preimage hO hW'
    have h_step_hyp_55156 : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, h_mem_hyp_1640 _ (h_step_hyp_47972 ξ hξ).1 h0⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (h_step_hyp_32062.mem_nhds h_step_hyp_55156) fun ζ hζ =>
        hz _ (h_mem_hyp _ (h_step_hyp_47972 ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12).differentiableWithinAt

end

theorem card_eq_lem_584 (V : MatrixLinearNs626 Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (h_step_hyp_61992 : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (polynomial_rings_eq_lem_148 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.core_arithmetic_eq_lem_244 φ) = Fintype.card K * dim ((MatrixLinearNs626.mk Ω₀ V.p V.Δ).core_arithmetic_eq_lem_244 φ) ∧
      dim (V.matrix_linear_eventually_lem_2 φ) = Fintype.card K * dim ((MatrixLinearNs626.mk Ω₀ V.p V.Δ).matrix_linear_eventually_lem_2 φ) := by
  set V₀ : MatrixLinearNs626 Y N := MatrixLinearNs626.mk Ω₀ V.p V.Δ with h_step_hyp_53970
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have h_step_hyp_45440 : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (h_step_hyp_61992 k ((E k).symm y)).symm
  have h_surj_hyp_32 : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => matrixLinearDef_1128 Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have h_step_hyp_59294 : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have h_step_hyp_6300 : ∀ k f, V.ComplexAnalyticNs154 f → V₀.ComplexAnalyticNs154 (T k f) := fun k f hf =>
    matrix_linear_prop_of_cont_lem_10 V Ω₀ (E k).continuous (hp k) (fun y hy => (h_step_hyp_61992 k y).2 (h0 hy)) hf
  have h_step_hyp_32156 : ∀ k g, V₀.ComplexAnalyticNs154 g → (∀ y ∉ Ω₀, g y = 0) → V.ComplexAnalyticNs154 (X' k g) := fun k g hg hz O σ hσ =>
    matrix_linear_prop_lem_618 V Ω₀ polynomial_rings_eq_lem_148 hg hz O ((E k).symm ∘ σ)
      (matrix_linear_prop_of_cont_lem_6 V (E k).symm.continuous (hps k) (fun y hy => (h_step_hyp_45440 k y).2 hy) hσ)
  have h_step_hyp_33356 : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((h_step_hyp_45440 k y).1 (h0 h))
  have polynomial_rings_eq_lem_126 : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have h_step_hyp_51296 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [polynomial_rings_eq_lem_126 k f y₀ hy₀] at this
    · exact submodule_eq_zero_lem_38 hA f hf y hy
  have h_inj_hyp_320 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [h_step_hyp_59294] using this
      · intro k' _ hk'
        rw [h_step_hyp_59294]
        refine submodule_eq_zero_lem_38 hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact submodule_eq_zero_lem_38 hA (g k) (hg k) y hy
  refine ⟨MatrixLinearNs422.card_eq_of_submodule_sum_lem _ _ T X' ?_ ?_ (h_step_hyp_51296 _ fun f hf => hf.2.1) (h_inj_hyp_320 _ fun f hf => hf.2.1),
    MatrixLinearNs422.card_eq_of_submodule_sum_lem _ _ T X' ?_ ?_ (h_step_hyp_51296 _ fun f hf => hf.2.1) (h_inj_hyp_320 _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨h_step_hyp_6300 k f hf, h_step_hyp_33356 k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [polynomial_rings_eq_lem_126 k f y hy', ← hφ k y]
    exact hC _ ((h_step_hyp_61992 k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨h_step_hyp_32156 k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [h_step_hyp_59294]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [h_surj_hyp_32]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨h_step_hyp_6300 k f hf, h_step_hyp_33356 k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.abs_le_lem_6 ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.abs_le_lem_6 ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.abs_le_lem_6 ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.abs_le_lem_6 ξ :=
        ⟨(h_step_hyp_61992 k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, polynomial_rings_eq_lem_126 k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨h_step_hyp_32156 k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.abs_le_lem_6 ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.abs_le_lem_6 ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.abs_le_lem_6 ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, h_step_hyp_59294, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.abs_le_lem_6 ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end Arithmetic2.MilnorWood.Core.MatrixLinearNs1564
