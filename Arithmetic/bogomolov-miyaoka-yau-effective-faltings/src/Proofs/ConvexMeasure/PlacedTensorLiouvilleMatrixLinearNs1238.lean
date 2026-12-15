module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart14
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralEq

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
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    ConvexMeasureNs1162.integrable_integral_eq_of_convex_tendsto_lem (convex_le_lem_4 F G) (tendsto_eq_lem_472 F G) (tendsto_eq_lem_624 F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace MatrixLinearNs1238
variable {F G : Chain2 L} {μ : Measure ℝ} (h : MatrixLinearNs1238 F G μ)
include h

theorem convex_measure_eq_lem_130 : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem integral_eq_lem_272 : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal convex_measure_le_lem_3202]

theorem integral_eq_lem_90 (r : ℝ) : coeffAbsSumDef G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.convex_measure_eq_lem_130
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem h.integrable _) lin, ← h.convex_measure_eq_lem_6880,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.integral_eq_lem_272, convex_measure_eq_lem_3784, smul_eq_mul]
  ring

theorem integrable_integral_eq_lem_36 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ integrableIntegralDef (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.convex_measure_eq_lem_130
  have e₁ : ∀ r, coeffAbsSumDef (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : coeffAbsSumDef (F.shift s) G r = coeffAbsSumDef F G (r - s) := by
      rw [coeffAbsSumDef, coeffAbsSumDef, ← convex_measure_le_lem_1800 s F.pt, ← shift_add, add_sub_cancel, convex_measure_mem_lem_274]
    simp only [this, h.convex_measure_eq_lem_6880, sub_sub_eq_add_sub]
  have e₂ : ∀ r, coeffAbsSumDef G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : coeffAbsSumDef G (F.shift s) r = coeffAbsSumDef G F (s + r) := by rw [coeffAbsSumDef, coeffAbsSumDef, convex_measure_mem_lem_274, ← shift_add, add_comm]
    simp only [this, h.integral_eq_lem_90, neg_add', sub_sub]
  have key := ConvexMeasureNs1162.integrable_exp_integral_eq_lem_2 (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [integral_eq_lem_396]
  exact (key ((integrable_lt_lem_8 _ _).add (integrable_lt_lem_8 _ _))).imp_right .symm

theorem integrable_integral_eq_lem : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.integrable_integral_eq_lem_36 0).1

theorem integral_eq_lem_396 : integrableIntegralDef F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := Chain2.ext (convex_measure_eq_lem_4136 _)
  simpa only [add_zero, zero] using (h.integrable_integral_eq_lem_36 0).2

end MatrixLinearNs1238

theorem convex_measure_eq_lem_3490 (s : ℝ) (F G : Chain2 L) :
    integrableIntegralDef (F.shift s) G ^ 2 = integrableIntegralDef F G ^ 2 + 2 * s * (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  have := h.convex_measure_eq_lem_130
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have convexMeasureDef_116 : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_integral_eq_lem.add lin
  rw [(h.integrable_integral_eq_lem_36 s).2, e, integral_add convexMeasureDef_116 (integrable_const _), integral_add h.integrable_integral_eq_lem lin,
    integral_const_mul, integral_const, h.mean, h.integral_eq_lem_272, h.integral_eq_lem_396, smul_eq_mul, mul_comm (rank L)]

theorem convex_measure_le_lem_1162 (F G : Chain2 L) : convexMeasureDef_34 F.pt G.pt ≤ √(rank L) * integrableIntegralDef F G := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  have := h.convex_measure_eq_lem_130
  have e : convexMeasureDef_34 F.pt G.pt = ∫ a, |a| ∂μ := by
    have : convexMeasureDef_34 F.pt G.pt = coeffAbsSumDef F G 0 + coeffAbsSumDef G F 0 := by simp only [coeffAbsSumDef, convex_measure_eq_lem_4136, convex_measure_le_lem_906]
    rw [this, h.convex_measure_eq_lem_6880, h.integral_eq_lem_90, ← integral_add (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem h.integrable 0)
      (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := ConvexMeasureNs1162.abs_integral_le_of_integrable_lem h.integrable h.integrable_integral_eq_lem
  rwa [← e, h.integral_eq_lem_272, ← h.integral_eq_lem_396, Real.sqrt_sq (sqrt_integral_le_lem F G)] at cs

theorem convex_measure_le_lem_3884 {F G : Chain2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : coeffAbsSumDef F G δ = 0) (h₂ : coeffAbsSumDef G F δ = 0) :
    integrableIntegralDef F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  have := h.convex_measure_eq_lem_130
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem h.integrable δ)).1 ((h.convex_measure_eq_lem_6880 δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem (X := fun a => -a) h.integrable.neg δ)).1 ((h.integral_eq_lem_90 δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_integral_eq_lem (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.integral_eq_lem_272, ← h.integral_eq_lem_396, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt convex_measure_le_lem_3202, mul_comm]

end Chain2
end PlacedTensorLiouville
