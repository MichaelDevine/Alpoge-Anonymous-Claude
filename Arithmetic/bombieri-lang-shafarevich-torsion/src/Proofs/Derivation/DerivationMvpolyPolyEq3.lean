module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391

namespace AuxNs4123

variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]

theorem of_mvpoly_lem_168 (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (aux_sym_636 c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * aux_sym_636 c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, aux_sym_636 c x (pderiv j (p * X k)) = aux_sym_636 c x (pderiv j p) * Sum.elim c x k +
        if j = k then aux_sym_636 c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [aux_sym_636, add_comm, mul_comm]
      · simp [aux_sym_636, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (aux_sym_636 c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [aux_sym_636]
    have hk' : aux_sym_636 c x (X k) = Sum.elim c x k := by cases k <;> simp [aux_sym_636]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem eq_of_mvpoly_poly_lem_26 (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (mvpolyPolyEvalDef_14 c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      mvpolyPolyEvalDef_14 c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      mvpolyPolyEvalDef_14 c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [mvpolyPolyEvalDef_14, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, of_mvpoly_lem_168, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring


end AuxNs4123

theorem aux_lem_16938 : AuxNs4123 := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := AuxNs4123.eq_of_mvpoly_poly_lem_26 D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      mvpolyPolyEvalDef_14 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [AuxNs4123.eq_of_mvpoly_poly_lem_26, hθ]
  simp only [AuxNs1544.AuxNs336]
  field_simp
  ring

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
