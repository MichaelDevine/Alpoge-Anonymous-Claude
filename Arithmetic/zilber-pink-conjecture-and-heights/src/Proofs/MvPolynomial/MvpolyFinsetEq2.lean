module
public import Proofs.NumberField.NumberFieldMvpolyComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

open MvPolynomial

namespace AuxNs5083

theorem mvpoly_eq_lem_236 {σ : Type} : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  unfold mvpolyCoeffSumDef_22
  rw [support_one]
  simp

theorem aux_sym_413 {σ : Type} : aux_sym_5167.V.aux_sym_7037.aux_sym_388 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (mvpoly_eq_lem_236 (σ := σ)).le
  simp only [mvpolyCoeffSumDef_22] at h
  exact h

theorem aux_lem_8754 (hM : AuxNs4723) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g P) (hQ : aux_sym_5167.V.aux_sym_7037.aux_sym_388 h Q) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := hM P Q
  have hP2 : mvpolyCoeffSumDef_22 P ≤ 2 ^ g := hP.2
  have h_step_21208 : mvpolyCoeffSumDef_22 Q ≤ 2 ^ h := hQ.2
  show mvpolyCoeffSumDef_22 (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 h_step_21208)

end AuxNs5083

open AuxNs5083 in
theorem aux_lem_5824 : AuxNs4723 → AuxNs5848 := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_sym_413 (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact aux_lem_8754 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302
