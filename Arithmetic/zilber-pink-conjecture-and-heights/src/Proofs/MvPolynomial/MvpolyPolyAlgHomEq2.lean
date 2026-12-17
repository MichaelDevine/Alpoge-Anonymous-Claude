import Proofs.NumberField.NumberFieldMvpolyPoly29

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs4162

theorem aux_sym_9093 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [aux_sym_636, subst] at hp ⊢ <;> rw [hp]

theorem eq_zero_of_mvpoly_alg_hom_lem_3 {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : aux_sym_636 (algebraMap F K ∘ c) T f = 0) : aux_sym_636 (algebraMap F S ∘ c) t f = 0 := by
  rw [aux_sym_9093] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem eq_of_mvpoly_poly_lem_7 {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : mvpolyPolyEvalDef_14 c t θ W = 0) :
    mvpolyPolyEvalDef_14 c t θ P = mvpolyPolyEvalDef_14 c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem eq_zero_of_mvpoly_poly_lem_14 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, aux_sym_636 c t (P.coeff k) = 0) : mvpolyPolyEvalDef_14 c t θ P = 0 := by
  rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end AuxNs4162

open AuxNs4162 in
theorem aux_lem_28885 : AuxNs4162 := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW aux_sym_2099 h_step_30850 hP t θ hθ
  have hR := aux_sym_2099 (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← eq_of_mvpoly_poly_lem_7 _ _ _ W P h_step_30850]; exact hP)
  rw [eq_of_mvpoly_poly_lem_7 _ _ _ W P hθ]
  exact eq_zero_of_mvpoly_poly_lem_14 _ _ _ _ fun k => eq_zero_of_mvpoly_alg_hom_lem_3 c hT t (hR k)

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
