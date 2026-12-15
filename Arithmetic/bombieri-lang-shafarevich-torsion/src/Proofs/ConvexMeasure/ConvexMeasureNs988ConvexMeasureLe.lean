import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214.ConvexMeasureNs988
variable {n : ℕ}

theorem convex_measure_le_lem_674 {g : CoreArithmeticNs1920 n} (h : g.PosSemidef) (w : E n) : 0 ≤ convexMeasureDef_628 g w := by
  have h1 := h.dotProduct_mulVec_nonneg (star w)
  rw [star_star] at h1
  exact (Complex.nonneg_iff.1 h1).1

theorem cont_matrix_tendsto_eq_lem (g g' : CoreArithmeticNs1920 n) (ε : ℝ) (w : E n) : convexMeasureDef_628 (g + (ε : ℂ) • g') w = convexMeasureDef_628 g w + ε * convexMeasureDef_628 g' w := by
  unfold convexMeasureDef_628
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem convexMeasureDef_2 {Z : MatrixLinearNs2890 n} (μ : Measure Z.M) [IsFiniteMeasure μ] {u : ℝ × Z.M → ℝ} (h : Continuous u) :
    Tendsto (fun ε : ℝ => ∫ x, u (ε, x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, u (0, x) ∂μ)) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (ε : ℝ) (x : Z.M) => u (ε, x)) h isCompact_univ
  simp only [Measure.restrict_univ] at h1
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end ProjectiveVarieties.CoreArithmeticNs3214.ConvexMeasureNs988
