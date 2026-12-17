module

public import Proofs.Measure.MeasureFilterDistLe16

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

theorem dist_eq_lem_6 (x y : X) :
    aux_sym_2804 (mid x y) ^ 2 = (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [nnreal_eq_lem_27, aux_eq_lem_14871, mul_pow, aux_eq_lem_15214, dist_lem]; push_cast; ring

theorem dist_eq_lem_133 {z x y : X} (e : aux_sym_6129 z (x ⊞₂ y) = aux_sym_6129 z x + aux_sym_6129 z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have aux_sym_7077 : dist z (aux_sym_3431 x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := aux_eq_lem_5588 z x y
    rw [e] at h1
    have h2 := dist_eq_lem_6 x y
    simp only [aux_sym_6129] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := dist_lem_14 (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ aux_sym_7077
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (aux_sym_3431 z x (1 / 2)) (aux_sym_3431 z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_eq_lem_957 x z, aux_eq_lem_957 y z, hm']; push_cast; ring

end aux_sym_10020

end aux_sym_4249
