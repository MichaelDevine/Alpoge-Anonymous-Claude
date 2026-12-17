import Proofs.NumberField.NumberFieldMvpolyCardDefs
import Proofs.NumberField.NumberFieldMvpolyMatrix110

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037

namespace AuxNs1390

def coeffSumDef_11 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_finset_lem_12 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    coeffSumDef_11 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem aux_le_lem_4107 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffSumDef_11 (P + Q) ≤
    coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 (P + Q) _ support_add, coeff_sum_eq_of_finset_lem_12 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_sum_eq_of_finset_lem_12 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_finset_lem_17 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_11 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSumDef_11]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (aux_le_lem_4107 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_lem_20747 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffSumDef_11 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffSumDef_11]
  · simp [coeffSumDef_11, support_monomial, hc]

theorem eq_of_mvpoly_lem_291 {σ : Type} (P : MvPolynomial σ ℤ) : coeffSumDef_11 (-P) = coeffSumDef_11 P := by
  simp [coeffSumDef_11, support_neg]

theorem le_of_mvpoly_lem_106 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : coeffSumDef_11 (rename e P) ≤
    coeffSumDef_11 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, aux_lem_20747]

theorem aux_sym_10023 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) :
    aux_sym_388 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (le_of_mvpoly_lem_106 e P).trans h.2⟩

theorem aux_lem_16499 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (eq_of_mvpoly_lem_291 P).le.trans h.2⟩

end AuxNs1390

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
