import Proofs.MatrixLinear.PolynomialRingsNs1370MvpolyPolyLin
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ : Type} [Field κ]

variable {Ω : Type} [Field Ω] [Algebra κ Ω]
theorem artin_galois_not_lem_26 (j : MatrixLinearNs2040 κ 2 →ₐ[κ] Ω) {m : ℕ} (H : Fin 4 → MatrixLinearNs2040 κ 2) (h : ∀ i, (H i).IsHomogeneous m) (a : Fin 3 → Ω)
    (c0 : j (H 0) ≠ 0) (e : ∀ i : Fin 3, j (H i.succ) = j (H 0) * a i) : ¬ AlgebraicIndependent κ a := fun core_arithmetic_le_lem_2850 => by
  obtain ⟨n, dep, -⟩ := sum_prod_prop_of_lin_indep_lem H h
  refine dep (.of_comp j.toLinearMap ?_)
  have h_eq_hyp_7516 := (basisMonomials (Fin 3) κ).linearIndependent.comp (fun α : Fin 3 → Fin (n + 1) =>
    (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ) : Fin 3 →₀ ℕ)) fun α β h => funext fun i => Fin.ext (congrFun
      (Finsupp.equivFunOnFinite.symm.injective h) i)
  have L1 := h_eq_hyp_7516.map' (aeval a : MvPolynomial (Fin 3) κ →ₐ[κ] Ω).toLinearMap
    (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 core_arithmetic_le_lem_2850))
  have L := L1.map' (LinearMap.mulLeft κ (j (H 0) ^ (3 * n))) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ c0)))
  refine (congrArg (fun v : (Fin 3 → Fin (n + 1)) → Ω => LinearIndependent κ v) (funext fun α => ?_)).mpr L
  have le : ∑ i, (α i : ℕ) ≤ 3 * n := by rw [Fin.sum_univ_three]; omega
  show j (H 0 ^ (3 * n - ∑ i, (α i : ℕ)) * ∏ i : Fin 3, H i.succ ^ (α i : ℕ)) =
    j (H 0) ^ (3 * n) * aeval a (basisMonomials (Fin 3) κ (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)))
  have k : aeval a (basisMonomials (Fin 3) κ (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))) = ∏ i, a i ^ (α i : ℕ) := by
    simp only [coe_basisMonomials, aeval_monomial, map_one, one_mul]
    exact Finsupp.prod_fintype _ _ fun _ => pow_zero _
  rw [k, map_mul, map_pow, map_prod]
  simp only [map_pow, e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel le]
theorem artin_galois_eq_lem_2108 (x : Fin (2 + 1) → Ω) (a : Fin 3 → Ω) (m : ∀ i, a i ∈ adjoin κ (linear_recurrence_le_lem x)) : ¬ AlgebraicIndependent κ a := by
  choose P Q d h1 h2 h3 h4 using fun i => polynomial_rings_exists_lem_574 (m i)
  have q0 := h3 0
  have witt_subspace_eq_lem_336 := h3 1
  have core_arithmetic_exists_lem_182 := h3 2
  refine artin_galois_not_lem_26 (aeval x) (m := d 0 + d 1 + d 2) ![Q 0 * Q 1 * Q 2, P 0 * Q 1 * Q 2, Q 0 * P 1 * Q 2, Q 0 * Q 1 * P 2]
    (fun i => ?_) a ?_ fun i => ?_
  · fin_cases i
    exacts [((h2 0).mul (h2 1)).mul (h2 2), ((h1 0).mul (h2 1)).mul (h2 2), ((h2 0).mul (h1 1)).mul (h2 2),
      ((h2 0).mul (h2 1)).mul (h1 2)]
  · show aeval x (Q 0 * Q 1 * Q 2) ≠ 0
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero q0 witt_subspace_eq_lem_336) core_arithmetic_exists_lem_182
  · fin_cases i
    · show aeval x (P 0 * Q 1 * Q 2) = aeval x (Q 0 * Q 1 * Q 2) * a 0
      rw [h4 0]; simp only [map_mul]; field_simp
    · show aeval x (Q 0 * P 1 * Q 2) = aeval x (Q 0 * Q 1 * Q 2) * a 1
      rw [h4 1]; simp only [map_mul]; field_simp
    · show aeval x (Q 0 * Q 1 * P 2) = aeval x (Q 0 * Q 1 * Q 2) * a 2
      rw [h4 2]; simp only [map_mul]; field_simp

end ArtinGaloisNs2890.PolynomialRingsNs1370
