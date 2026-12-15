import Proofs.PolynomialRings.FieldSized2Part2
import Proofs.WittSubspace.PolynomialRingsNs106SystemPart3

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm

namespace WittSubspaceNs218

def mvpolyPolySuppDef_64 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    mvpolyPolySuppDef_64 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (P + Q) ≤
    mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) _ support_add, coeff_sum_mem_of_mvpoly_poly_lem_74 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_74 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_poly_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_64]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_eq_zero_lem_20 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyPolySuppDef_64]
  · simp [mvpolyPolySuppDef_64, support_monomial, hc]

theorem mvpoly_poly_supp_eq_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (-P) = mvpolyPolySuppDef_64 P := by
  simp [mvpolyPolySuppDef_64, support_neg]

theorem abelian_heights_le_of_mvpoly_poly_lem_26 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (rename e P) ≤
    mvpolyPolySuppDef_64 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_20]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) :
    Bounded2 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (abelian_heights_le_of_mvpoly_poly_lem_26 e P).trans h.2⟩

theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (mvpoly_poly_supp_eq_lem_42 P).le.trans h.2⟩

end WittSubspaceNs218

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
