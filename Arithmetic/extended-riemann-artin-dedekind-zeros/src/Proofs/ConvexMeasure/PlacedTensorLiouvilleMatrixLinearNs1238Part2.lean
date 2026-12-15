module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart3

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs2062 ConvexMeasureNs1242
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

structure MatrixLinearNs1238 (F G : Chain2 L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024
  convex_measure_eq_lem_6880 : ∀ r, coeffAbsSumDef F G r = ∫ a, max (a - r) 0 ∂μ

theorem convex_measure_exists_lem_198 (F G : Chain2 L) : ∃ μ, MatrixLinearNs1238 F G μ := by
  obtain ⟨μ, hm, hi, he, hl⟩ := ConvexMeasureNs1162.integrable_integral_eq_of_convex_tendsto_lem (convex_le_lem_4 F G) (tendsto_eq_lem_472 F G)
    (tendsto_eq_lem_624 F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace MatrixLinearNs1238
variable {F G : Chain2 L} {μ : Measure ℝ} (h : MatrixLinearNs1238 F G μ)
include h

theorem convex_measure_eq_lem_130 : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem integral_eq_lem_272 : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal ConvexMeasureNs1242.convex_measure_le_lem_3202]

theorem integral_eq_lem_90 (r : ℝ) : coeffAbsSumDef G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.convex_measure_eq_lem_130
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.integral_eq_lem_272, ← h.convex_measure_eq_lem_6880, convex_measure_eq_lem_3784 F G r]
  ring

theorem integrable_integral_eq_lem_36 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ integrableIntegralDef (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.convex_measure_eq_lem_130
  have e (r : ℝ) : coeffAbsSumDef (F.shift s) G r + coeffAbsSumDef G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : coeffAbsSumDef (F.shift s) G r = coeffAbsSumDef F G (r - s) := by
      simp only [coeffAbsSumDef, convex_measure_mem_lem_274]
      rw [← ConvexMeasureNs1242.convex_measure_le_lem_1800 s F.pt, ← ConvexMeasureNs1242.shift_add, add_sub_cancel]
    have e2 : coeffAbsSumDef G (F.shift s) r = coeffAbsSumDef G F (r + s) := by
      simp only [coeffAbsSumDef, convex_measure_mem_lem_274, ← ConvexMeasureNs1242.shift_add]
    rw [e1, e2, h.convex_measure_eq_lem_6880, h.integral_eq_lem_90]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := ConvexMeasureNs1162.integrable_exp_integral_eq_lem_2 (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((integrable_lt_lem_8 _ G).add
      (integrable_lt_lem_8 G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [Chain2.integral_eq_lem_396, hq]; simp only [e]⟩

theorem integrable_integral_eq_lem : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.integrable_integral_eq_lem_36 0).1

theorem integral_eq_lem_396 : integrableIntegralDef F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := Chain2.ext (by simp [ConvexMeasureNs1242.convex_measure_eq_lem_4136])
  simpa [e] using (h.integrable_integral_eq_lem_36 0).2

end MatrixLinearNs1238

theorem convex_measure_eq_lem_3490 (s : ℝ) (F G : Chain2 L) :
    integrableIntegralDef (F.shift s) G ^ 2 = integrableIntegralDef F G ^ 2 + 2 * s * (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  have := h.convex_measure_eq_lem_130
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.integrable_integral_eq_lem_36 s).2, h.integral_eq_lem_396, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.integrable_integral_eq_lem.add j) (integrable_const _),
    integral_add h.integrable_integral_eq_lem j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.integral_eq_lem_272]
  ring

theorem convex_measure_le_lem_1162 (F G : Chain2 L) : convexMeasureDef_34 F.pt G.pt ≤ √(rank L) * integrableIntegralDef F G := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  have := h.convex_measure_eq_lem_130
  have hd : convexMeasureDef_34 F.pt G.pt = coeffAbsSumDef F G 0 + coeffAbsSumDef G F 0 := by
    simp only [coeffAbsSumDef, ConvexMeasureNs1242.convex_measure_eq_lem_4136, convexMeasureDef_34, ConvexMeasureNs2062.rel]
    rw [inf_comm G.pt]; linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 F.pt G.pt]
  rw [hd, h.convex_measure_eq_lem_6880, h.integral_eq_lem_90, ← integral_add (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem h.integrable 0)
    (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (ConvexMeasureNs1162.abs_integral_le_of_integrable_lem (X := fun a => a) h.integrable h.integrable_integral_eq_lem).trans_eq ?_
  rw [h.integral_eq_lem_272, ← h.integral_eq_lem_396, Real.sqrt_sq (sqrt_integral_le_lem F G)]

theorem convex_measure_le_lem_3884 {F G : Chain2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : coeffAbsSumDef F G δ = 0)
    (h₂ : coeffAbsSumDef G F δ = 0) :
    integrableIntegralDef F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  have := h.convex_measure_eq_lem_130
  have matrix_linear_mem_lem_1776 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem h.integrable δ)).1 ((h.convex_measure_eq_lem_6880 δ).symm.trans h₁)
  have matrix_linear_ne_zero_lem_38 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (X := fun a => -a) h.integrable.neg δ)).1 ((h.integral_eq_lem_90 δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (sqrt_integral_le_lem F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.integral_eq_lem_396, mul_pow, Real.sq_sqrt ConvexMeasureNs1242.convex_measure_le_lem_3202, ← h.integral_eq_lem_272]
  exact (integral_mono_ae h.integrable_integral_eq_lem (integrable_const _) hb).trans_eq (by simp [mul_comm])

end Chain2
end PlacedTensorLiouville
