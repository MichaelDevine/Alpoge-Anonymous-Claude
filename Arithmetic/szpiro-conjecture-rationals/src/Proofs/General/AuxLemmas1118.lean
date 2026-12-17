import Proofs.MvPolynomial.MvpolyNnrealCard2
import Proofs.General.AuxLemmas624
import Proofs.General.ExpLe

namespace aux_sym_5167.AuxStruct14
open aux_sym_4157

theorem aux_lem_33332 {ε K K' : ℝ} (hK : K ≤ K') (h : NaturalInequalityAtInternal ε K) : NaturalInequalityAtInternal ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem aux_le_lem_8217 (x : ℕ) : 2 * aux_sym_8097 3 x ≤ aux_sym_8097 3 (x + 1) := by
  have h : aux_sym_8097 2 x + 1 ≤ aux_sym_8097 2 (x + 1) := E.AuxNs6786.aux_le_lem_8774 2 x 1
  calc 2 * aux_sym_8097 3 x = 2 ^ (aux_sym_8097 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ aux_sym_8097 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = aux_sym_8097 3 (x + 1) := rfl

theorem aux_le_lem_3748 {A x : ℕ} (hA : A < aux_sym_8097 3 x) : 3 ^ A ≤ aux_sym_8097 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ aux_sym_8097 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (aux_le_lem_8217 x))
    _ = aux_sym_8097 4 (x + 1) := rfl

theorem aux_lem_25896 : auxDef_2375 := by
  intro n A x hA h
  refine aux_lem_33332 ?_ (E.AuxNs377.aux_lem_19779 n A h)
  exact_mod_cast aux_le_lem_3748 hA

end aux_sym_5167.AuxStruct14
