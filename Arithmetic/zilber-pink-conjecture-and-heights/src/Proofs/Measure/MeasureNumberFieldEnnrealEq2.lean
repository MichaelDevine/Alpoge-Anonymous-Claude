module
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161
open aux_sym_4249 aux_sym_10020 AuxNs355

theorem aux_eq_lem_2236 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.aux_sym_228.aux_sym_347 q).step ((D.aux_sym_5734 : ℝ) - j) = (D.aux_sym_10797 (j + 1) (j + 1)).map (aux_sym_10033.aux_sym_8762 q (j + 1)) := by
  have hidx : D.aux_sym_204 ((D.aux_sym_5734 : ℝ) - j) = j + 1 := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_204
    have hc : ⌈((D.aux_sym_5734 : ℝ) - (j : ℝ))⌉ = (D.aux_sym_5734 : ℤ) - j := by
      rw [show ((D.aux_sym_5734 : ℝ) - (j : ℝ)) = (((D.aux_sym_5734 : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.aux_sym_7152 (D.aux_sym_204 ((D.aux_sym_5734 : ℝ) - j))).aux_sym_347 q = _
  rw [D.aux_eq_lem_8791 _ hq, hidx]

end aux_sym_9833.Field.AuxNs4978.AuxNs1161
