import Proofs.PolynomialRings.PolynomialRingsNs478DiffOnDiff

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs478
open Hyperbolic (Space2 matrixNormSumDef)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem matrix_linear_prop_lem_2050 (hφ : IsLogNormAbsEventuallyPred τ φ a) (hψ : IsLogNormAbsEventuallyPred τ ψ b) : IsLogNormAbsEventuallyPred τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem matrix_linear_eq_lem_8778 (c : ℝ) (hφ : IsLogNormAbsEventuallyPred τ φ a) : IsLogNormAbsEventuallyPred τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem matrix_linear_prop_lem_614 (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (h : C.IsConvexMeasurePropPred2 β e σ r) {B : X → ℝ}
    (hB : C.MatrixLinearNs220 B) (i : Fin k) : ∃ a : ℤ, IsLogNormAbsEventuallyPred (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have h_step_hyp_61992 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [PolynomialRingsNs84.norm_eventually_lem_4 (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := log_norm_abs_eventually_lem (g := fun j => W j ∘ σ i)
    (fun j => polynomial_rings_prop_lem_56 sh hC h (hW j) i) (h_step_hyp_61992.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [h_step_hyp_61992, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem matrix_linear_prop_lem_1234 (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (h : C.IsConvexMeasurePropPred2 β e σ r) {φ : X → ℝ}
    (hφ : C.MatrixLinearNs48 φ) (i : Fin k) : ∃ a : ℤ, IsLogNormAbsEventuallyPred (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := matrix_linear_prop_lem_614 sh hC h hB i
  obtain ⟨a', ha'⟩ := matrix_linear_prop_lem_614 sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using matrix_linear_prop_lem_2050 ha (matrix_linear_eq_lem_8778 (-1) ha')

theorem matrix_linear_exists_lem_1006 (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (h : C.IsConvexMeasurePropPred2 β e σ r) {φ : X → ℝ}
    (hφ : C.ConvexMeasureAlgebraNs φ) (i : Fin k) : ∃ a, IsLogNormAbsEventuallyPred (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (matrix_linear_prop_lem_614 sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, matrix_linear_prop_lem_2050 ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, matrix_linear_eq_lem_8778 c ha⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs478
