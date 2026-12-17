module
public import Proofs.MvPolynomial.MvpolyExpLog

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303.AuxNs47

namespace AuxNs4506

theorem aux_le_lem_4983 {a A : ℕ} (hA : aux_sym_4185 a 3 ≤ A) : aux_sym_4185 a 1 + 3 ≤ A := by
  have hc : 1000 ≤ aux_sym_4185 a 1 := by
    unfold aux_sym_4185
    simp only [pow_one]
    omega
  have h3 : aux_sym_4185 a 3 = aux_sym_4185 a 1 ^ 3 := by
    unfold aux_sym_4185
    rw [pow_one]
  have h_step_32201 : aux_sym_4185 a 1 + 3 ≤ aux_sym_4185 a 1 ^ 3 := by
    rw [show aux_sym_4185 a 1 ^ 3 = aux_sym_4185 a 1 * aux_sym_4185 a 1 * aux_sym_4185 a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem aux_le_lem_6078 {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ aux_sym_217 a A L i ∧ aux_sym_217 a A L i ≤ aux_sym_217 a A L (i + 1) := by
  intro i
  have step : ∀ j, aux_sym_217 a A L j ≤ aux_sym_217 a A L (j + 1) := by
    intro j
    show aux_sym_217 a A L j ≤ A * (aux_sym_217 a A L j + aux_sym_4185 a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem aux_le_lem_5415 {a A L : ℕ} (hA : aux_sym_4185 a 3 ≤ A) (hL : 0 < L) :
    ∀ i, aux_sym_217 a A L i + aux_sym_4185 a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := aux_le_lem_4983 hA
  intro i
  induction i with
  | zero =>
    show L + aux_sym_4185 a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (aux_sym_217 a A L i + aux_sym_4185 a 1) + 2 + aux_sym_4185 a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (aux_sym_217 a A L i + aux_sym_4185 a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end AuxNs4506

theorem aux_sym_1745 : AuxNs4506 := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := AuxNs4506.aux_le_lem_4983 hA; omega
  exact ⟨(AuxNs4506.aux_le_lem_6078 h1 i).1, (AuxNs4506.aux_le_lem_6078 h1 i).2, AuxNs4506.aux_le_lem_5415 hA hL i⟩

end aux_sym_5167.V.AuxNs1303.AuxNs47
