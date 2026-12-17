import Proofs.NumberField.NumberFieldMvpolyPoly8
import Proofs.MvPolynomial.MvpolyIdealEqZero
import Proofs.MvPolynomial.MvpolySubmoduleIdealEq20
import Proofs.MvPolynomial.MvpolyIdealCoeffEq
import Proofs.MvPolynomial.MvpolyMatrixAlgHomEq3
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero6
import Proofs.MvPolynomial.MvpolyPolyIdealEq17
import Proofs.MvPolynomial.MvpolyPolyMatrix123
import Proofs.MvPolynomial.MvpolyPolyRingHomEq35
import Proofs.MvPolynomial.MvpolyAlgHomFinset16
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq17
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero3

namespace aux_sym_5167.AuxNs409

open MvPolynomial AuxNs3220

private def auxDef_11620 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => auxDef_11620 q (m ^ 2) + m - 1

private theorem aux_lt_lem_894 : ∀ q m, 0 < m → 0 < auxDef_11620 q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := aux_lt_lem_894 q (m ^ 2) (pow_pos hm 2)
    simp only [auxDef_11620]
    omega

private theorem aux_le_lem_9742 : ∀ q m, 0 < m → auxDef_11620 q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [auxDef_11620]
  | q + 1, m, hm => by
    have ih := aux_le_lem_9742 q (m ^ 2) (pow_pos hm 2)
    have aux_sym_5406 : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [aux_sym_5406] at ih
    simp only [auxDef_11620]
    rw [add_mul, one_mul]
    omega

private theorem aux_lt_lem_961 : ∀ q m, 0 < m → mvpolyIdealAevalDef_15 q m (auxDef_11620 q m)
  | 0, m, _ => aux_lem_26265 m
  | q + 1, m, hm =>
    aux_sym_6890 aux_lem_2978 q m _
      (aux_lem_29938 aux_lem_16973 aux_lem_2417 aux_lem_4490 aux_lem_16747 aux_sym_5775 aux_lem_32724 q m _ hm
        (aux_lt_lem_894 q (m ^ 2) (pow_pos hm 2)) (aux_lt_lem_961 q (m ^ 2) (pow_pos hm 2)))

theorem aux_lem_7117 : mvpolyAevalDef_2 := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact aux_lem_26265 0 ι K f hf hz g (by simpa [auxDef_743] using hg)
    | succ q => exact aux_lem_19231 q _ ι K f hf hz g hg
  · exact aux_lem_16973 K q (auxDef_11620 q m) (auxDef_743 q m) _ (aux_le_lem_9742 q m hm)
      (fun g' hg' => aux_lt_lem_961 q m hm ι K f hf hz g' hg') g hg

end aux_sym_5167.AuxNs409
