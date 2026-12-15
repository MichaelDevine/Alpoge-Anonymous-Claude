import Proofs.PolynomialRings.PolynomialRingsNs84MvpolyPolyAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1986ConvexMeasureLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1986
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} {C : MatrixLinearNs626 X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem log_norm_abs_iff_lem (hΔ : C.Δ ≠ 0) : C.IsMvpolyPolyLogExistsPred16 φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (PolynomialRingsNs84.mvpoly_poly_abs_eq_zero_lem_2 hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [PolynomialRingsNs84.euclid_norm_eq_lem_4] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (PolynomialRingsNs84.mvpoly_poly_abs_ne_zero_lem_20 s).symm⟩
    rw [PolynomialRingsNs84.euclid_norm_eq_lem_4]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem convex_measure_le_of_sum_lem_6 (hΔ : C.Δ ≠ 0) (hφ : C.IsMvpolyPolyLogExistsPred16 φ δ) (hψ : C.IsMvpolyPolyLogExistsPred16 ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (log_norm_abs_iff_lem hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (log_norm_abs_iff_lem hΔ).1 hψ
  refine sub_nonpos.1 (convex_measure_le_of_log_norm_lem_2 (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem artin_galois_eq_lem_4052 (hΔ : C.Δ ≠ 0) (h : C.IsMvpolyPolyLogExistsPred16 φ δ) : C.degree_2 φ = δ := by
  have h_closed_hyp_32 : {δ' | C.IsMvpolyPolyLogExistsPred16 φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (convex_measure_le_of_sum_lem_6 hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (convex_measure_le_of_sum_lem_6 hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [MatrixLinearNs626.degree_2, h_closed_hyp_32, csSup_singleton]

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1986
