module

public import Proofs.Measure.MeasureIntegralPolyEq
public import Proofs.Measure.MeasureIntegrableIntegralEq4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem AuxNs4555.aux_lem_33220 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (p p' y y' : X) :
    aux_sym_6129 y y' - √(dist p p' ^ 2 + aux_sym_2804 y ^ 2 - 2 * (aux_sym_6129 p' y - aux_sym_6129 p y)) * aux_sym_2804 y' ≤ aux_sym_6129 p' y' - aux_sym_6129 p y' := by
  have aux_sym_3679 : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + aux_sym_2804 y ^ 2 - 2 * (aux_sym_6129 p' y - aux_sym_6129 p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := aux_lem_27896 p' p y
    rw [dist_lem, dist_lem, aux_eq_lem_15214, aux_sym_876 _ p', aux_sym_876 p p']
    linarith
  have h₁ := (dist_le_lem_5 y' _ _).trans (mul_le_mul_of_nonneg_left aux_sym_3679 (aux_sym_6881 y'))
  have h₂ := aux_lem_27896 y' p y
  rw [aux_sym_876 y y', aux_sym_876 p' y', aux_sym_876 p y']
  linarith

namespace AuxStruct209
variable (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def aux_sym_700 (z z' : M.F) (q : ℕ) : ℝ := aux_sym_6129 (auxDef_6773 z' q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 z q) (c.aux_sym_3864 g hg q)

theorem tendsto_nhds_lem_113 (z z' : M.F) :
    Tendsto (fun q : ℕ => c.aux_sym_700 hg z z' q / q) atTop (𝓝 (c.aux_sym_281 g z' - c.aux_sym_281 g z)) := by
  simpa only [aux_sym_700, ← sub_div, sub_sub_sub_cancel_right] using (c.tendsto_nhds_lem_195 hg z').sub (c.tendsto_nhds_lem_195 hg z)
end AuxStruct209

theorem AuxNs4555.le_of_tendsto_nhds_lem_3 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (aux_sym_6589 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu aux_sym_6589 fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem AuxNs4555.tendsto_nhds_lem_188 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem AuxNs4555.aux_eq_lem_16369 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end aux_sym_10033
end aux_sym_4249
