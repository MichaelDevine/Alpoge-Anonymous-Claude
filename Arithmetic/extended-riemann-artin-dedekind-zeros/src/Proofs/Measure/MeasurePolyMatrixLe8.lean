module
public import Proofs.Measure.MeasureIntegralPolyEq5
public import Proofs.Measure.MeasureIntegrableIntegralEq46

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
  have aux_sym_3399 : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + aux_sym_2804 y ^ 2 - 2 * (aux_sym_6129 p' y - aux_sym_6129 p y) := by
    rw [dist_lem, aux_eq_lem_15214, dist_lem p p', aux_sym_876 (p ⊞₂ y) p', aux_sym_876 p p']; linarith [aux_lem_27896 p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le aux_sym_3399) (aux_sym_6881 y')
  linarith [aux_lem_27896 y' p y, dist_le_lem_5 y' (p ⊞₂ y) p', aux_sym_876 y y', aux_sym_876 p y', aux_sym_876 p' y']

namespace AuxStruct209
variable (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def aux_sym_700 (z z' : M.F) (q : ℕ) : ℝ := aux_sym_6129 (auxDef_6773 z' q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 z q) (c.aux_sym_3864 g hg q)

theorem tendsto_nhds_lem_113 (z z' : M.F) :
    Tendsto (fun q : ℕ => c.aux_sym_700 hg z z' q / q) atTop (𝓝 (c.aux_sym_281 g z' - c.aux_sym_281 g z)) := by
  refine ((c.tendsto_nhds_lem_195 hg z').sub (c.tendsto_nhds_lem_195 hg z)).congr fun q => by
    rw [aux_sym_700, ← sub_div]; ring_nf
end AuxStruct209

theorem AuxNs4555.le_of_tendsto_nhds_lem_3 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (aux_sym_6589 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu aux_sym_6589 fun q => div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem AuxNs4555.tendsto_nhds_lem_188 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq =>
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem AuxNs4555.aux_eq_lem_16369 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [show √q * a * (√q * b) = (√q * √q) * (a * b) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end aux_sym_10033
end aux_sym_4249
