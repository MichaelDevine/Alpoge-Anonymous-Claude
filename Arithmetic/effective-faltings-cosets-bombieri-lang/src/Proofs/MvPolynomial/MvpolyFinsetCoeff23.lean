module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly119

@[expose] public section

namespace AuxNs3019

open Finset

private theorem aux_lem_27462 : mvpolyDef_55 0 := by
  intro F hF η _ δ hδ
  have hFc : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [hFc, h, map_zero, map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨(F.coeff 0).natAbs, 0, fun X _ a b _ => ?_⟩
  have h_step_40890 : aux_sym_4560 F (F.coeff 0).natAbs a b = 0 := by
    classical
    unfold aux_sym_4560
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, -, h_step_2415, hdvd⟩
    rw [hFc, MvPolynomial.eval_C] at hdvd
    have h1 : (p : ℤ) ∣ F.coeff 0 := (dvd_pow_self _ two_ne_zero).trans hdvd
    have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hc0
    rw [Int.natAbs_natCast] at h2
    omega
  rw [h_step_40890, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

theorem aux_lem_28517 : auxDef_1644 := by
  intro aux_sym_5024 n
  induction n with
  | zero => exact aux_lem_27462
  | succ n ih => exact aux_sym_5024 n ih

end AuxNs3019
