import Proofs.NumberField.NumberFieldZmodDist

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6508

theorem det_eq_lem_53 (N : ℤ) : (AuxNs2799.aux_sym_118 N).det = 1 := by
  simp [AuxNs2799.aux_sym_118, Matrix.det_fin_two_of]

theorem aux_le_lem_1220 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : aux_sym_109 (AuxNs2799.aux_sym_118 N) ≤ H := by
  unfold aux_sym_109
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [AuxNs2799.aux_sym_118]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem aux_ne_lem_206 {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => aux_sym_9362 F (AuxNs2799.aux_sym_118 (N v)) 0 0 * aux_sym_9362 F (AuxNs2799.aux_sym_118 (N w)) 0 1 ≠
      aux_sym_9362 F (AuxNs2799.aux_sym_118 (N v)) 0 1 * aux_sym_9362 F (AuxNs2799.aux_sym_118 (N w)) 0 0 := by
  intro v w hvw h
  simp [AuxNs2799.aux_sym_118, aux_sym_9362] at h
  exact hvw (hN h).symm

end AuxNs6508

open AuxNs6508 in
theorem aux_sym_1451 : AuxNs6508 := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => aux_sym_9362 A.F (AuxNs2799.aux_sym_118 (N v))
                  det := fun v => by rw [← Int.cast_det, det_eq_lem_53, Int.cast_one]; exact one_ne_zero
                  aux_sym_6434 := aux_ne_lem_206 hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  aux_sym_9587 := fun v => AuxNs2799.aux_sym_118 (N v)
                  cast := fun _ => rfl
                  one := fun v => det_eq_lem_53 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => aux_le_lem_1220 (hle v) hH }
           aux_sym_9587 := fun _ => rfl
           aux_sym_5829 := fun _ => rfl
           range := fun _ => rfl
           aux_sym_7207 := rfl
           inj := hN
           le := hle }⟩

end aux_sym_5167.aux_sym_10058.AuxNs263
