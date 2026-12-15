module
public import Proofs.PolynomialRings.Sized2MvpolyPolyStruct320

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

open MvPolynomial

namespace PolynomialRingsNs1716

theorem mvpoly_poly_eq_lem_2614 {σ : Type} : IsMvpolyPolySuppLePred22 (1 : MvPolynomial σ ℤ) = 1 := by
  unfold IsMvpolyPolySuppLePred22
  rw [support_one]
  simp

theorem mvpoly_poly_eq_lem_34 {σ : Type} : Arithmetic2.V.EffectiveForm.Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (mvpoly_poly_eq_lem_2614 (σ := σ)).le
  simp only [IsMvpolyPolySuppLePred22] at h
  exact h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hM : PolynomialRingsNs1594) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : Arithmetic2.V.EffectiveForm.Bounded2 g P) (hQ : Arithmetic2.V.EffectiveForm.Bounded2 h Q) :
    Arithmetic2.V.EffectiveForm.Bounded2 (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := hM P Q
  have hP2 : IsMvpolyPolySuppLePred22 P ≤ 2 ^ g := hP.2
  have h_le_hyp_5894 : IsMvpolyPolySuppLePred22 Q ≤ 2 ^ h := hQ.2
  show IsMvpolyPolySuppLePred22 (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 h_le_hyp_5894)

end PolynomialRingsNs1716

open PolynomialRingsNs1716 in
theorem abs_eq_lem_306 : PolynomialRingsNs1594 → ConvexMeasureNs1882 := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvpoly_poly_eq_lem_34 (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2
