import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

section

noncomputable section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceDegreeNs

namespace WittSubspaceDegreeNs2

open MvPolynomial WittJetPolynomials

section h_step_hyp_25286

def IsWittSubspaceLtPred44 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then IsWittSubspaceLtPred44 step k else 0) j
termination_by j

theorem witt_subspace_eq_lem_2248 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (core_arithmetic_exists_lem_630 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    IsWittSubspaceLtPred44 step j = step (IsWittSubspaceLtPred44 step) j := by
  rw [IsWittSubspaceLtPred44]
  exact core_arithmetic_exists_lem_630 _ _ _ fun k hk => by simp [hk]

end h_step_hyp_25286

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_le_of_witt_lem {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end WittSubspaceDegreeNs2

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceDegreeNs
