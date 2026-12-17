import Proofs.General.AuxLemmas639

open Polynomial

namespace aux_sym_5167.AuxNs5216.AuxNs1151

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem aeval_mem_of_intermediate_field_poly_lem {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : ε ∈ O) {Q : E[X]} (hQ : ∀ i, (Q.coeff i : L) ∈ O) : aeval ε Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hQ i) (pow_mem hε i)

private theorem aux_eq_lem_235 {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {m : ℕ} (hm : m ≠ 0) : O.valuation (m : L) = 1 := by
  have aux_sym_8036 : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  have hinv : (m : L)⁻¹ ∈ O := by
    rw [← map_natCast (algebraMap k L), ← map_inv₀]
    exact hk _
  have hu : IsUnit (⟨(m : L), natCast_mem O m⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨(m : L)⁻¹, hinv⟩ : O) (Subtype.ext (by simp [aux_sym_8036]))
  exact (O.valuation_eq_one_iff _).mp hu

theorem poly_coeff_lt_of_intermediate_field_lem {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hε : O.valuation ε = 1)
    (h : ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (aeval ε Q) < 1 ∧
      O.valuation (aeval ε (derivative Q)) = 1 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have h_step_20031 : ε ∈ O := (O.valuation_le_one_iff ε).mp hε.le
  have hP : ∃ n, ∃ Q : E[X], Q.natDegree = n ∧ (∀ i, (Q.coeff i : L) ∈ O) ∧
      O.valuation (Q.leadingCoeff : L) = 1 ∧ O.valuation (aeval ε Q) < 1 :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, rfl, hQ⟩
  obtain ⟨Q, h_step_22423, aux_sym_9943, hQl, h_step_40344⟩ := Nat.find_spec hP
  refine ⟨Q, aux_sym_9943, h_step_40344, ?_⟩
  have aux_sym_1930 : Q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, leadingCoeff_C] at hQl
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at h_step_40344
    exact absurd hQl (ne_of_lt h_step_40344)
  have h_step_3241 : ∀ i, ((derivative Q).coeff i : L) ∈ O := fun i => by
    rw [coeff_derivative]
    push_cast
    exact mul_mem (aux_sym_9943 _) (add_mem (natCast_mem O i) (one_mem O))
  have hle : O.valuation (aeval ε (derivative Q)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (aeval_mem_of_intermediate_field_poly_lem h_step_20031 h_step_3241)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_step_44293 : O.valuation ((derivative Q).leadingCoeff : L) = 1 := by
    rw [leadingCoeff_derivative]
    push_cast
    rw [map_mul, hQl, aux_eq_lem_235 hk aux_sym_1930, one_mul]
  have aux_sym_2099 := Nat.find_min' hP ⟨derivative Q, rfl, h_step_3241, h_step_44293, hlt⟩
  rw [natDegree_derivative, ← h_step_22423] at aux_sym_2099
  omega

end aux_sym_5167.AuxNs5216.AuxNs1151
