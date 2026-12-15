import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

open Polynomial

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs424

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem artin_galois_mem_of_coeff_lem_4 {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : ε ∈ O) {Q : E[X]} (hQ : ∀ i, (Q.coeff i : L) ∈ O) : aeval ε Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hQ i) (pow_mem hε i)

private theorem val_eq_lem_12 {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {m : ℕ} (hm : m ≠ 0) : O.valuation (m : L) = 1 := by
  have coeff_ne_zero_of_val_lem : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  have hinv : (m : L)⁻¹ ∈ O := by
    rw [← map_natCast (algebraMap k L), ← map_inv₀]
    exact hk _
  have hu : IsUnit (⟨(m : L), natCast_mem O m⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨(m : L)⁻¹, hinv⟩ : O) (Subtype.ext (by simp [coeff_ne_zero_of_val_lem]))
  exact (O.valuation_eq_one_iff _).mp hu

theorem deriv_coeff_val_lt_lem {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hε : O.valuation ε = 1)
    (h : ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (aeval ε Q) < 1 ∧
      O.valuation (aeval ε (derivative Q)) = 1 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have h_mem_hyp_1602 : ε ∈ O := (O.valuation_le_one_iff ε).mp hε.le
  have hP : ∃ n, ∃ Q : E[X], Q.natDegree = n ∧ (∀ i, (Q.coeff i : L) ∈ O) ∧
      O.valuation (Q.leadingCoeff : L) = 1 ∧ O.valuation (aeval ε Q) < 1 :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, rfl, hQ⟩
  obtain ⟨Q, h_nat_deg_hyp_20, matrix_linear_eq_lem_12664, hQl, h_eq_hyp_7032⟩ := Nat.find_spec hP
  refine ⟨Q, matrix_linear_eq_lem_12664, h_eq_hyp_7032, ?_⟩
  have core_arithmetic_le_lem_1142 : Q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, leadingCoeff_C] at hQl
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at h_eq_hyp_7032
    exact absurd hQl (ne_of_lt h_eq_hyp_7032)
  have h_step_hyp_3686 : ∀ i, ((derivative Q).coeff i : L) ∈ O := fun i => by
    rw [coeff_derivative]
    push_cast
    exact mul_mem (matrix_linear_eq_lem_12664 _) (add_mem (natCast_mem O i) (one_mem O))
  have hle : O.valuation (aeval ε (derivative Q)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (artin_galois_mem_of_coeff_lem_4 h_mem_hyp_1602 h_step_hyp_3686)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_discr_eq_hyp_4 : O.valuation ((derivative Q).leadingCoeff : L) = 1 := by
    rw [leadingCoeff_derivative]
    push_cast
    rw [map_mul, hQl, val_eq_lem_12 hk core_arithmetic_le_lem_1142, one_mul]
  have artin_galois_exists_of_submodule_matrix_lem := Nat.find_min' hP ⟨derivative Q, rfl, h_step_hyp_3686, h_discr_eq_hyp_4, hlt⟩
  rw [natDegree_derivative, ← h_nat_deg_hyp_20] at artin_galois_exists_of_submodule_matrix_lem
  omega

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs424
