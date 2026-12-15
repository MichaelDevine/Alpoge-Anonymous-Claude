module
public import Proofs.WittSubspace.WittSubspaceNs836AbsEqPred42

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.WittSubspaceNs836
open MvPolynomial Arithmetic2.V.EffectiveForm MatrixLinearNs24

private theorem polynomial_rings_eq_of_prime_lem_34 {p : ℕ} (hp : p.Prime) {S : Type*} [CommRing S]
    (h : (p : S) = 0) (a : S) : (-a) ^ p = -a ^ p := by
  have e := core_arithmetic_eq_of_prime_lem_24 hp a (-a)
  rw [add_neg_cancel, zero_pow hp.ne_zero, h, zero_mul, add_zero] at e
  linear_combination -e

private theorem mvpoly_poly_eq_of_matrix_lem_10 {ι K : Type} [CommRing K] {w : ι → K} {y : K}
    (hy : y ∈ Subring.closure (Set.range w)) : ∃ q : MvPolynomial ι ℤ, aeval w q = y := by
  have : y ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact hy
  rwa [Algebra.adjoin_range_eq_range_aeval] at this

private theorem artin_galois_eq_of_mvpoly_poly_lem_160 {κ ι T : Type*} [CommRing T] (y : ι → T) (Z : κ → MvPolynomial ι ℤ)
    (F : MvPolynomial κ ℤ) : aeval y (aeval Z F) = aeval (fun o => aeval y (Z o)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]
  | mul_X F i hF => rw [map_mul, map_mul, map_mul, hF, aeval_X, aeval_X]

private theorem mvpoly_poly_eq_zero_of_prime_lem (chain : IsMvpolyPolyDerivExistsPred4) {𝒞 : Cone} {g r k : ℕ} {𝓗 : WittSubspaceLawsNs2 𝒞 g}
    {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K] [Fintype τ] [DecidableEq τ] {w : ι → K}
    (Λ : MatrixLinearStruct160 𝓗 σ w τ) (p : ℕ) [hp : Fact p.Prime] (c : 𝒞.θ) :
    ∃ ξ : MvPolynomial ι ℤ, ∀ (S : Type) [CommRing S] (x : ι → S) (δ : MvPolynomial ι ℤ → S),
      (p : S) = 0 → Specialises w x → IsMvpolyPolyPropPred126 p (ArtinGaloisNs1256.primePrimeDef w) x δ →
      δ (X (Λ.point (.inl c))) =
        aeval x ξ + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p := by
  obtain ⟨P, hP⟩ := Λ.simple c
  dsimp only at hP
  obtain ⟨hP0, ⟨core_arithmetic_exists_lem_828, h_step_hyp_11768⟩, h_step_hyp_29500⟩ := hP
  obtain ⟨q, hq⟩ := mvpoly_poly_eq_of_matrix_lem_10 h_step_hyp_11768
  obtain ⟨Q, hQ⟩ := chain p (Option τ) P
  set Z : Option τ → MvPolynomial ι ℤ := fun o => X (Λ.point (.inl (o.elim c Λ.free))) with IsConvexMeasureExistsPred82
  refine ⟨-(aeval Z Q * q ^ p), fun S _ x δ hpS hx hδ => ?_⟩
  have hw : ∀ F, aeval w (aeval Z F) = aeval (fun o => w (Λ.point (.inl (o.elim c Λ.free)))) F :=
    fun F => by rw [artin_galois_eq_of_mvpoly_poly_lem_160]; simp [IsConvexMeasureExistsPred82]
  have hxz : ∀ F, aeval x (aeval Z F) = aeval (fun o => x (Λ.point (.inl (o.elim c Λ.free)))) F :=
    fun F => by rw [artin_galois_eq_of_mvpoly_poly_lem_160]; simp [IsConvexMeasureExistsPred82]
  have h1 := hx (aeval Z (pderiv none P) * q - 1) (by
    rw [map_sub, map_mul, map_one, hw, hq, mul_inv_cancel₀ core_arithmetic_exists_lem_828, sub_self])
  have h2 := fun t => hx (aeval Z (pderiv none P) * X (Λ.tangent t (.inl c)) + aeval Z (pderiv (some t) P))
    (by rw [map_add, map_mul, hw, hw, aeval_X]; exact h_step_hyp_29500 t)
  have h0 : δ (aeval Z P) = 0 := hδ.2 _ (by
    show aeval w (aeval Z P) = 0
    rw [hw]; exact hP0)
  have hc := hQ (MvPolynomial ι ℤ) S (aeval x).toRingHom δ Z hpS hδ.1
  have e : ((aeval x).toRingHom ∘ Z) = fun o => x (Λ.point (.inl (o.elim c Λ.free))) := by
    funext o; simp [IsConvexMeasureExistsPred82]
  rw [e, Fintype.sum_option] at hc
  erw [h0] at hc
  simp only [map_sub, map_mul, map_one, map_add, hxz, aeval_X] at h1 h2
  simp only [map_neg, map_mul, map_pow, hxz]
  simp only [IsConvexMeasureExistsPred82, Option.elim_none, Option.elim_some] at hc
  generalize (fun o : Option τ => x (Λ.point (.inl (o.elim c Λ.free)))) = polynomial_rings_eq_lem_4492 at h1 h2 hc ⊢
  have hE : ∀ t, aeval polynomial_rings_eq_lem_4492 (pderiv (some t) P) ^ p =
      -(aeval polynomial_rings_eq_lem_4492 (pderiv none P) ^ p * x (Λ.tangent t (.inl c)) ^ p) := fun t => by
    rw [show aeval polynomial_rings_eq_lem_4492 (pderiv (some t) P) = -(aeval polynomial_rings_eq_lem_4492 (pderiv none P) * x (Λ.tangent t (.inl c))) by
      linear_combination h2 t, polynomial_rings_eq_of_prime_lem_34 hp.out hpS, mul_pow]
  have hs : ∑ t, -(aeval polynomial_rings_eq_lem_4492 (pderiv none P) ^ p * x (Λ.tangent t (.inl c)) ^ p) *
      δ (X (Λ.point (.inl (Λ.free t)))) = -(aeval polynomial_rings_eq_lem_4492 (pderiv none P) ^ p *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hu : aeval polynomial_rings_eq_lem_4492 (pderiv none P) ^ p * aeval x q ^ p = 1 := by
    rw [← mul_pow, sub_eq_zero.1 h1, one_pow]
  simp only [hE] at hc
  rw [hs] at hc
  generalize δ (X (Λ.point (.inl c))) = supp_coeff_eq_lem_16 at hc ⊢
  generalize (∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p) = s at hc ⊢
  linear_combination (-(aeval x q ^ p)) * hc - (supp_coeff_eq_lem_16 - s) * hu

public theorem combinatorics_graph_eq_lem_328 : IsAbsEqPred42 := by
  intro chain 𝒞 g r k 𝓗 σ ι K τ _ _ _ _ w Λ p hp
  choose ξ hξ using mvpoly_poly_eq_zero_of_prime_lem chain Λ p
  exact ⟨ξ, fun S _ x δ hpS hx hδ c => hξ c S x δ hpS hx hδ⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.WittSubspaceNs836
