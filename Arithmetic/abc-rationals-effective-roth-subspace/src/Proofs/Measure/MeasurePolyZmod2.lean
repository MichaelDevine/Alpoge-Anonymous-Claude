module

public import Proofs.Measure.MeasureMvpolyPoly3
import Proofs.Matrix.MatrixDetZmodLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem AuxNs1909.of_zmod_lem_148 (P : AuxNs1909 p M) (j : OnePoint (ZMod p)) : AuxNs2652 (P.H j) ((p + 1) * P.c.R) :=
  AuxNs5490.of_zmod_lem_148 P j
theorem AuxNs1909.aux_lem_16775 (P : AuxNs1909 p M) : AuxNs2652 P.aux_sym_318 ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((AuxNs5490.aux_lem_3719 P).box (P.c.aux_sym_3811.smul p)).mono (le_of_eq (by ring))
theorem AuxNs1909.finset_sum_le_lem_110 (P : AuxNs1909 p M) (n : ℕ) : aux_sym_3844.aux_sym_6360 (P.E (n + 1)) ≤ aux_sym_3844.aux_sym_6360 (P.E n) +
    ∑ i ∈ Finset.range (n + 2), aux_sym_3844.aux_sym_6360 (P.aux_sym_318.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (AuxNs5490.finset_sum_le_lem_30 P (n + 1)).trans (add_le_add (AuxNs5490.aux_le_lem_2411 P) le_rfl)
theorem AuxNs1909.aux_decl_293 (P : AuxNs1909 p M) : ∀ᶠ n : ℕ in atTop, aux_sym_3844.aux_sym_6360 (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.aux_sym_127 - (n + 1) * aux_decl_680 P.aux_sym_318 ((p ^ 2 + p + 1) * P.c.R) +
      aux_decl_620 P.aux_sym_318 ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, aux_sym_3844.aux_sym_6360 (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      aux_sym_3844.aux_sym_6360 (P.aux_sym_318.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [AuxNs5490.aux_eq_lem_3083, aux_sym_3844.aux_eq_zero_lem_1398] using AuxNs5490.finset_sum_le_lem_30 P 0
    | succ n ih => exact ((P.finset_sum_le_lem_110 n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (aux_sym_10033.AuxNs5490.finset_sum_le_lem_40 P.aux_lem_16775 (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end aux_sym_4249.aux_sym_1256
