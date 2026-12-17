import Foundations.WittVector.WittMvpolyPoly2

section

noncomputable section

namespace aux_sym_4781.aux_sym_9190.AuxNs351

namespace AuxNs702

open MvPolynomial aux_sym_6310

section h_step_22373

def auxDef_10403 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then auxDef_10403 step k else 0) j
termination_by j

theorem aux_eq_lem_10471 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (aux_sym_5024 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    auxDef_10403 step j = step (auxDef_10403 step) j := by
  rw [auxDef_10403]
  exact aux_sym_5024 _ _ _ fun k hk => by simp [hk]

end h_step_22373

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem aux_sym_6705 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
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
    (AuxNs199.aux_sym_79 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end AuxNs702

end aux_sym_4781.aux_sym_9190.AuxNs351
