import Proofs.Measure.MeasureMvpolyPolyEq4
import Proofs.Measure.MeasureComplexTendstoLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} {C : aux_sym_2191 X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem complex_norm_iff_lem (hΔ : C.Δ ≠ 0) : C.auxDef_8461 φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (AuxNs329.mvpoly_eval_eq_zero_of_complex_lem hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [AuxNs329.norm_eq_lem_50] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (AuxNs329.aux_eq_lem_10858 s).symm⟩
    rw [AuxNs329.norm_eq_lem_50]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem le_of_complex_sum_lem (hΔ : C.Δ ≠ 0) (hφ : C.auxDef_8461 φ δ) (hψ : C.auxDef_8461 ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (complex_norm_iff_lem hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (complex_norm_iff_lem hΔ).1 hψ
  refine sub_nonpos.1 (le_of_complex_norm_lem_6 (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem aux_eq_lem_6499 (hΔ : C.Δ ≠ 0) (h : C.auxDef_8461 φ δ) : C.aux_sym_327 φ = δ := by
  have h_step_10179 : {δ' | C.auxDef_8461 φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (le_of_complex_sum_lem hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (le_of_complex_sum_lem hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [aux_sym_2191.aux_sym_327, h_step_10179, csSup_singleton]

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
