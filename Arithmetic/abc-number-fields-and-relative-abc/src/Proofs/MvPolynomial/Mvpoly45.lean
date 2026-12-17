import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs14
import Proofs.Galois.GaloisIntermediateFieldNumberField40

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs3550

theorem aux_lem_33424 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_32 P Q
  have h' : aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P + aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18
    omega
  exact h.trans h'

theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_131 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end AuxNs3550

end aux_sym_5167.V.aux_sym_7037.AuxNs32
