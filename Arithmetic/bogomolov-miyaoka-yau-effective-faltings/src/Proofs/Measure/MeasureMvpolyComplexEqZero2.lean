import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_eq_zero_lem_715 (l : AuxNs263) (X : Type) [TopologicalSpace X]
    (C : aux_sym_2191 X 1) (hC : C.mvpolyEvalDef_9) : C.aux_sym_327 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have aux_sym_3024 : C.AuxNs3221 f := (l.aux_sym_11016 1 X C hC).1 1
  have aux_sym_8036 : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f aux_sym_3024 aux_sym_8036
  have h_step_55675 : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [h_step_55675] at h

theorem aux_lem_11783 : auxDef_5245 := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, h_step_13132⟩ := l.aux_sym_1207 X C hC
  have h1 := hE X C k β e σ r B m hC h_step_13132 hB hm
  have h0 := hE X C k β e σ r 0 1 hC h_step_13132 (l.aux_sym_11016 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := aux_eq_zero_lem_715 l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [aux_sym_2191.aux_sym_2928]
  push_cast at h0 ⊢
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs20
