module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal23

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

theorem aeval_of_mvpoly_lem_86 {σ τ R : Type*} [CommSemiring R] {w : σ → ℕ × ℕ}
    {φ : MvPolynomial σ R} {d : ℕ × ℕ} (hφ : φ.IsWeightedHomogeneous w d) (g : σ → MvPolynomial τ R)
    (hg : ∀ i, (g i).IsHomogeneous (w i).2) : (aeval g φ).IsHomogeneous d.2 := by
  rw [aeval_def]
  apply IsHomogeneous.sum
  intro μ hμ
  rw [← zero_add d.2]
  apply IsHomogeneous.mul (isHomogeneous_C _ _) _
  convert! IsHomogeneous.prod _ _ (fun k ↦ (w k).2 * μ k) _
  · rw [Finsupp.mem_support_iff] at hμ
    rw [← hφ hμ, Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum]
    simp [mul_comm]
  · rintro k -
    exact (hg k).pow _

theorem aux_lem_7382 : mvpolyDef_74 := by
  intro F _ r ι ρ s n z y b a
  apply aeval_of_mvpoly_lem_86 (s.homogeneous a b)
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · exact IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _

end aux_sym_5167.AuxNs3151.AuxNs963
