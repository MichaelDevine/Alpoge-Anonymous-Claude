import Proofs.AbelianHeights.CoreArithmeticNs12ZmodZmod22

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

open MvPolynomial

namespace PolynomialRingsNs1228

theorem card_prop_of_mvpoly_poly_lem {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) (p : Fin 3 × Fin 3) : (zmodZmodDef_22 Λ G p).IsHomogeneous (N - 1 + Λ.card) := by
  unfold zmodZmodDef_22
  by_cases hc : p.1 ∈ Λ
  · have hk : (Λ.erase p.1).card = Λ.card - 1 := Finset.card_erase_of_mem hc
    have h1 : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨_, hc⟩
    have e : N - 1 + Λ.card = N - 1 + 1 + (Λ.erase p.1).card := by omega
    rw [ite_eq_left hc, e]
    exact ((hG.pderiv (i := p.1)).mul (isHomogeneous_X F p.1)).mul (isHomogeneous_X_pow p.2 _)
  · rw [ite_eq_right hc, Finset.erase_eq_of_notMem hc, mul_one]
    exact (hG.pderiv (i := p.1)).mul (isHomogeneous_X_pow p.2 _)

theorem deriv_eq_zero_of_mvpoly_poly_lem_30 {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {t : Fin 3 → AlgebraicClosure F} (ht : ∀ p, aeval t (zmodZmodDef_22 Λ G p) = 0) {j : Fin 3} (hj : t j ≠ 0)
    (c : Fin 3) : aeval t (pderiv c G) * (if c ∈ Λ then t c else 1) = 0 := by
  have h := ht (c, j)
  simp only [zmodZmodDef_22, map_mul, map_pow, aeval_X] at h
  have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hj)
  split_ifs at h' ⊢ <;> simpa using h'

theorem deriv_sum_eq_of_mvpoly_poly_lem_76 {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hG : G.IsHomogeneous N)
    (t : Fin 3 → AlgebraicClosure F) : ∑ c, t c * aeval t (pderiv c G) = N * aeval t G := by
  have h := congrArg (aeval t) hG.sum_X_mul_pderiv
  simpa [map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] using h

end PolynomialRingsNs1228

open PolynomialRingsNs1228 in
theorem polynomial_rings_eq_lem_6476 : PolynomialRingsNs1228 := by
  intro N F _ _ Λ G hN hG hS
  refine ⟨card_prop_of_mvpoly_poly_lem hG, fun t ht => ?_⟩
  by_contra matrix_linear_exists_lem_1318
  obtain ⟨j, hj⟩ := Function.ne_iff.mp matrix_linear_exists_lem_1318
  have hj' : t j ≠ 0 := hj
  have core_arithmetic_eq_lem_15176 := deriv_eq_zero_of_mvpoly_poly_lem_30 ht hj'
  have hsum : ∑ c, t c * aeval t (pderiv c G) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h := core_arithmetic_eq_lem_15176 c
    by_cases hc : c ∈ Λ
    · rw [ite_eq_left hc] at h
      rw [mul_comm]
      exact h
    · rw [ite_eq_right hc, mul_one] at h
      rw [h, mul_zero]
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have h_ne_zero_hyp_1506 : aeval t G = 0 := by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_76 hG t] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨c, hc0, h_card_le_hyp_218⟩ := hS t matrix_linear_exists_lem_1318 h_ne_zero_hyp_1506
  have h := core_arithmetic_eq_lem_15176 c
  by_cases hc : c ∈ Λ
  · rw [ite_eq_left hc] at h
    exact (mul_ne_zero hc0 (h_card_le_hyp_218 hc)) h
  · rw [ite_eq_right hc, mul_one] at h
    exact hc0 h

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12
