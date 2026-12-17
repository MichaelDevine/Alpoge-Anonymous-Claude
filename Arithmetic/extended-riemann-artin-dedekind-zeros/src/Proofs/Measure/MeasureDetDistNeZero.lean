module

public import Proofs.Measure.MeasureDistNnrealEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureDetNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_10207.AuxNs124

theorem dist_sum_ne_zero_of_nnreal_lem (w : aux_sym_9833.AuxNs1686) {m : ℕ} (D : aux_sym_10033.AuxStruct29 w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.aux_sym_49 (X u) (ρ u) (B u) (o u)) (h_step_4520 : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = aux_sym_10033.aux_decl_664 R (t u • X u)) :
    ∃ D' : aux_sym_10033.AuxStruct29 w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.AuxNs1526 (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => AuxNs6573.aux_lem_24895 (hX u) (ht u) (h_step_4520 u)
  choose z hzI h_step_10735 h_step_11302 h_step_43703 hzi using hs
  have hint : ∀ u, aux_sym_10033.AuxNs2652 (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : aux_sym_10033.AuxStruct29 w.A.M m := ⟨D.g, D.det, D.aux_sym_6434, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, h_step_10735, h_step_11302, h_step_43703, ?_⟩
  intro p hp
  refine (aux_sym_10033.dist_sum_le_lem_20 D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end aux_sym_10207.AuxNs124.MeasureDetNs3
