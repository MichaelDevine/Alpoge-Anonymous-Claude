import Proofs.Measure.MeasureMvpolyComplex11

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1479
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem aux_lem_26980 (hφ : complexEventuallyNhdsDef_13 τ φ a) (hψ : complexEventuallyNhdsDef_13 τ ψ b) : complexEventuallyNhdsDef_13 τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem aux_lem_20623 (c : ℝ) (hφ : complexEventuallyNhdsDef_13 τ φ a) : complexEventuallyNhdsDef_13 τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem aux_exists_lem_152 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (h : C.mvpolyComplexContinuousDef β e σ r) {B : X → ℝ}
    (hB : C.AuxNs670 B) (i : Fin k) : ∃ a : ℤ, complexEventuallyNhdsDef_13 (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have h_step_54887 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [AuxNs329.complex_nhds_ne_lem (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := complex_eventually_le_lem_4 (g := fun j => W j ∘ σ i)
    (fun j => of_complex_lem_18 sh hC h (hW j) i) (h_step_54887.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [h_step_54887, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem aux_exists_lem_288 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (h : C.mvpolyComplexContinuousDef β e σ r) {φ : X → ℝ}
    (hφ : C.AuxNs179 φ) (i : Fin k) : ∃ a : ℤ, complexEventuallyNhdsDef_13 (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := aux_exists_lem_152 sh hC h hB i
  obtain ⟨a', ha'⟩ := aux_exists_lem_152 sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using aux_lem_26980 ha (aux_lem_20623 (-1) ha')

theorem aux_exists_lem_382 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (h : C.mvpolyComplexContinuousDef β e σ r) {φ : X → ℝ}
    (hφ : C.AuxNs627 φ) (i : Fin k) : ∃ a, complexEventuallyNhdsDef_13 (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (aux_exists_lem_152 sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, aux_lem_26980 ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, aux_lem_20623 c ha⟩

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1479
