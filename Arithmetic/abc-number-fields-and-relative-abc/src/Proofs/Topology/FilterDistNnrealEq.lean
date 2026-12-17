module

public import Proofs.Measure.MeasureFilterDistEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249

namespace aux_sym_10020
variable {X Y : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
open AuxNs355

theorem aux_eq_lem_5588 (z x y : X) : aux_sym_6129 z (mid x y) = aux_sym_6129 z (x ⊞₂ y) / 2 := by
  rw [nnreal_eq_lem_27, eq_of_nnreal_lem_359]; push_cast; ring

theorem dist_eq_lem_6 (x y : X) : aux_sym_2804 (mid x y) ^ 2 = (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [nnreal_eq_lem_27, aux_eq_lem_14871, mul_pow, aux_eq_lem_15214, dist_lem]; push_cast; ring

theorem dist_eq_lem_133 {z x y : X} (e : aux_sym_6129 z (x ⊞₂ y) = aux_sym_6129 z x + aux_sym_6129 z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (aux_sym_3431 x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, dist_lem z, aux_eq_lem_5588, dist_eq_lem_6, e, dist_lem z x, dist_lem z y]; ring
  have flat := dist_lem_14 (by norm_num) cn aux_sym_8482 aux_sym_8482
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [aux_sym_7494 x, aux_sym_7494 y, box, box, dist_eq_of_nnreal_lem, mul_pow, mid, mid, flat]
  push_cast; ring

end aux_sym_10020

end aux_sym_4249
