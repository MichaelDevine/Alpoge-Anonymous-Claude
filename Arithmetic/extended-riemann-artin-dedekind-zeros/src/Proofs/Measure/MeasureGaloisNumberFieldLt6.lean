module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs548
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lt_lem_627 (E : AuxNs3964 L) {r q : ℕ} (hr : 1 ≤ r) (t : ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) :
    E.finsetDef_11 (fun j => if j < r then max t 0 else 0) r X = t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have h0 : ∀ i ∈ Finset.range (k + 1), i ≠ k →
      ((fun j : ℕ => if j < k + 1 then max t 0 else 0) i -
          (fun j : ℕ => if j < k + 1 then max t 0 else 0) (i + 1)).toNNReal •
        aux_sym_9505 E.w.W (E.aux_sym_81 (i + 1) X) = 0 := by
    intro i hi hik
    have h1 : i < k + 1 := Finset.mem_range.1 hi
    have h2 : i + 1 < k + 1 := by omega
    simp only [if_pos h1, if_pos h2, sub_self, Real.toNNReal_zero]
    exact aux_sym_10020.zero_smul' _
  unfold aux_sym_10207.AuxNs3964.finsetDef_11
  rw [aux_sym_9833.eq_of_finset_lem_228 _ _ hk h0]
  simp only [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl (k + 1)), sub_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right t 0)]

end aux_sym_10207.AuxNs3964.AuxNs548

end

