import Proofs.Matrix.MatrixZmodPrime8

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_10020

namespace AuxNs1166

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_le_of_nnreal_lem_25 {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_step_46627 : (c + 2) * aux_sym_2804 z ^ 2 - κ ≤ aux_sym_6129 h z)
    (h_step_12512 : dist h V ≤ c * aux_sym_2804 z) (hzV : aux_sym_6129 z V = 2 * aux_sym_2804 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := aux_lem_27896 h (c • z) V
  rw [eq_of_nnreal_lem_359] at hy
  have hn := aux_eq_lem_15214 (c • z) V
  rw [aux_eq_lem_14871, aux_sym_1725] at hn
  have hsq : dist h V ^ 2 ≤ (c * aux_sym_2804 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_step_12512 2
  rw [dist_lem] at hsq
  have hd := dist_lem h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_nnreal_eq_lem_6 {z V : X} {κ : ℝ} (h_step_29830 : aux_sym_6129 V V + 4 * aux_sym_2804 z ^ 2 - 4 * aux_sym_6129 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_lem V ((2 : ℝ≥0) • z)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359, ← aux_sym_2604, aux_sym_876 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_step_29830]
  ring_nf

theorem dist_nnreal_le_lem (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← aux_sym_2792 c 2 z]
  simpa using dist_lem_19 (c • z) V (c • z) ((2 : ℝ≥0) • z)

end AuxNs1166

theorem aux_lem_12717 : AuxNs1166 := by
  intro p _ _ W h z V c κ h_step_46627 h_step_12512 hzV h_step_29830
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (AuxNs1166.dist_le_of_nnreal_lem_25 h_step_46627 h_step_12512 hzV) (AuxNs1166.dist_nnreal_le_lem z V c)
    _ = √(2 * κ) := by rw [zero_add, AuxNs1166.dist_nnreal_eq_lem_6 h_step_29830]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
