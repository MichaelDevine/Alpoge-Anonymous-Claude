import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyRingHomNs3

theorem aux_eq_lem_5541 {R S : Type} [CommRing R] [CommRing S] (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (φ : R →+* S)
    (G : AuxNs781 R) : aux_sym_42 Δ (map φ G) = φ (aux_sym_42 Δ G) := by
  simp only [aux_sym_42, coeff_map, MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

private theorem eval_eq_of_ring_hom_lem_2 {ι : Type} {S : Type} [CommRing S] (ψ : MvPolynomial ι ℤ →+* S)
    (p : Fin 3 → MvPolynomial ι ℤ) (q : AuxNs781 (MvPolynomial ι ℤ)) :
    eval (ψ ∘ p) (map ψ q) = ψ (eval p q) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  rfl

theorem eq_zero_of_mvpoly_eval_lem_3 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : mvpolyCoeffSumDef_32 δ Δ)
    {ι : Type} (F : AuxNs781 (MvPolynomial ι ℤ)) (p : Fin 3 → MvPolynomial ι ℤ) (i : Fin 3)
    (hF : F.IsHomogeneous δ) (hp : p i = 1) (h0 : eval p F = 0)
    (h1 : ∀ k, k ≠ i → eval p (pderiv k F) = 0) : aux_sym_42 Δ F = 0 := by
  have h2 : ∀ k, eval p (pderiv k F) = 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      have he := congrArg (eval p) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, nsmul_zero] at he
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [h1 b hb, mul_zero]) (by simp), hp, one_mul] at he
      exact he
    · exact h1 k hk
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply MvPolynomial.funext
  intro z
  set ψ : MvPolynomial ι ℤ →+* ℂ := eval₂Hom (Int.castRingHom ℂ) z with hψ
  rw [map_zero, map_zero, MvPolynomial.eval_map]
  change ψ (aux_sym_42 Δ F) = 0
  rw [← aux_eq_lem_5541]
  refine ((hΔ.2.2 ℂ (map ψ F) (hF.map ψ)).2 ⟨ψ ∘ p, ?_, ?_⟩)
  · intro h
    have := congrFun h i
    simp [hp] at this
  · funext k
    simp only [aux_sym_5438, Pi.zero_apply]
    change eval (ψ ∘ p) _ = 0
    rw [pderiv_map, eval_eq_of_ring_hom_lem_2, h2 k, map_zero]

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyRingHomNs3
