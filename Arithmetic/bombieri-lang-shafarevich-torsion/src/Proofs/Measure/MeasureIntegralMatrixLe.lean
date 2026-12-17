import Proofs.Measure.MeasurableMeasureIntegral32

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701.AuxNs3231
variable {n : ℕ}

theorem aux_le_lem_1675 {g : aux_sym_5046 n} (h : g.PosSemidef) (w : E n) : 0 ≤ auxDef_9734 g w := by
  have h1 := h.dotProduct_mulVec_nonneg (star w)
  rw [star_star] at h1
  exact (Complex.nonneg_iff.1 h1).1

theorem complex_eq_lem_740 (g g' : aux_sym_5046 n) (ε : ℝ) (w : E n) : auxDef_9734 (g + (ε : ℂ) • g') w = auxDef_9734 g w + ε * auxDef_9734 g' w := by
  unfold auxDef_9734
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem aux_decl_25 {Z : AuxNs6851 n} (μ : Measure Z.M) [IsFiniteMeasure μ] {u : ℝ × Z.M → ℝ} (h : Continuous u) :
    Tendsto (fun ε : ℝ => ∫ x, u (ε, x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, u (0, x) ∂μ)) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (ε : ℝ) (x : Z.M) => u (ε, x)) h isCompact_univ
  simp only [Measure.restrict_univ] at h1
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end aux_sym_7646.aux_sym_8701.AuxNs3231
