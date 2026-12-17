import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Proofs.Submodule.FinrankSubmoduleLinearMapEq5

noncomputable section

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core.MeasureSubmoduleNs
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def linearMapComplexIndicatorDef (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma indicator_eq_of_complex_lem (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    linearMapComplexIndicatorDef Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma aux_lem_12490 (V : aux_sym_2191 Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (h_step_54887 : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (AuxStruct22 N)} {σ : AuxStruct22 N → Y}
    (h : V.auxDef_2664 O σ) : V.auxDef_2664 O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨h_step_54887 _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma submodule_complex_eq_zero_lem_2 {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : aux_sym_2191 Y N) (Ω₀ : Set Y)

private lemma of_complex_continuous_lem_15 {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (h_step_54887 : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.aux_sym_8435 f) :
    (aux_sym_2191.mk Ω₀ V.p V.Δ).aux_sym_8435 (linearMapComplexIndicatorDef Ω₀ e f) := by
  intro O σ hσ
  have hs : V.auxDef_2664 O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨h_step_54887 _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, indicator_eq_of_complex_lem]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma of_complex_lem_227 (aux_sym_446 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (aux_sym_2191.mk Ω₀ V.p V.Δ).aux_sym_8435 g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.aux_sym_8435 g := by
  obtain ⟨W, hW, h_step_10076⟩ := isOpen_induced_iff.mp aux_sym_446.isOpen
  obtain ⟨W', hW', h_step_38980⟩ := isOpen_induced_iff.mp aux_sym_446.isClosed.isOpen_compl
  have aux_sym_5687 : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy h_step_4077 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := h_step_4077
    rw [h_step_10076] at this
    exact this
  have h_step_49 : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy h_step_4077 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := h_step_4077
    rw [h_step_38980] at this
    exact this
  have aux_sym_10936 : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← h_step_10076] at this
    exact this
  have h_step_20328 : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← h_step_38980] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, h_step_34771, h_step_42434⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have h_step_26234 : IsOpen (O ∩ σ ⁻¹' W) := h_step_34771.isOpen_inter_preimage hO hW
    have h_step_37497 : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, aux_sym_10936 _ (h_step_42434 ξ hξ).1 h0⟩
    have hs : (aux_sym_2191.mk Ω₀ V.p V.Δ).auxDef_2664 (O ∩ σ ⁻¹' W) σ :=
      ⟨h_step_26234, h_step_34771.mono inter_subset_left, fun ζ hζ =>
        ⟨aux_sym_5687 _ (h_step_42434 ζ hζ.1).1 hζ.2, (h_step_42434 ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ h_step_37497).differentiableAt (h_step_26234.mem_nhds h_step_37497)).differentiableWithinAt
  · have h_step_28282 : IsOpen (O ∩ σ ⁻¹' W') := h_step_34771.isOpen_inter_preimage hO hW'
    have h_step_48828 : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, h_step_20328 _ (h_step_42434 ξ hξ).1 h0⟩
    have aux_sym_398 : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (h_step_28282.mem_nhds h_step_48828) fun ζ hζ =>
        hz _ (h_step_49 _ (h_step_42434 ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq aux_sym_398).differentiableWithinAt

end

theorem card_eq_lem_185 (V : aux_sym_2191 Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (h_step_54887 : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (aux_sym_446 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.aux_decl_379 φ) = Fintype.card K * dim ((aux_sym_2191.mk Ω₀ V.p V.Δ).aux_decl_379 φ) ∧
      dim (V.aux_decl_76 φ) = Fintype.card K * dim ((aux_sym_2191.mk Ω₀ V.p V.Δ).aux_decl_76 φ) := by
  set V₀ : aux_sym_2191 Y N := aux_sym_2191.mk Ω₀ V.p V.Δ with h_step_47763
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have h_step_40108 : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (h_step_54887 k ((E k).symm y)).symm
  have h_step_22458 : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => linearMapComplexIndicatorDef Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have h_step_52463 : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have h_step_5501 : ∀ k f, V.aux_sym_8435 f → V₀.aux_sym_8435 (T k f) := fun k f hf =>
    of_complex_continuous_lem_15 V Ω₀ (E k).continuous (hp k) (fun y hy => (h_step_54887 k y).2 (h0 hy)) hf
  have h_step_28359 : ∀ k g, V₀.aux_sym_8435 g → (∀ y ∉ Ω₀, g y = 0) → V.aux_sym_8435 (X' k g) := fun k g hg hz O σ hσ =>
    of_complex_lem_227 V Ω₀ aux_sym_446 hg hz O ((E k).symm ∘ σ)
      (aux_lem_12490 V (E k).symm.continuous (hps k) (fun y hy => (h_step_40108 k y).2 hy) hσ)
  have h_step_29380 : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((h_step_40108 k y).1 (h0 h))
  have aux_sym_415 : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have h_step_45419 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [aux_sym_415 k f y₀ hy₀] at this
    · exact submodule_complex_eq_zero_lem_2 hA f hf y hy
  have h_step_51229 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [h_step_52463] using this
      · intro k' _ hk'
        rw [h_step_52463]
        refine submodule_complex_eq_zero_lem_2 hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact submodule_complex_eq_zero_lem_2 hA (g k) (hg k) y hy
  refine ⟨FinrankSubmoduleNs4.card_eq_of_submodule_linear_map_lem _ _ T X' ?_ ?_ (h_step_45419 _ fun f hf => hf.2.1) (h_step_51229 _ fun f hf => hf.2.1),
    FinrankSubmoduleNs4.card_eq_of_submodule_linear_map_lem _ _ T X' ?_ ?_ (h_step_45419 _ fun f hf => hf.2.1) (h_step_51229 _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨h_step_5501 k f hf, h_step_29380 k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [aux_sym_415 k f y hy', ← hφ k y]
    exact hC _ ((h_step_54887 k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨h_step_28359 k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [h_step_52463]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [h_step_22458]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨h_step_5501 k f hf, h_step_29380 k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.aux_sym_124 ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.aux_sym_124 ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.aux_sym_124 ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.aux_sym_124 ξ :=
        ⟨(h_step_54887 k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, aux_sym_415 k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨h_step_28359 k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.aux_sym_124 ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.aux_sym_124 ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.aux_sym_124 ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, h_step_52463, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.aux_sym_124 ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end aux_sym_5167.aux_sym_7962.Core.MeasureSubmoduleNs
