module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private theorem coeff_eq_of_mvpoly_complex_lem_7 (d e : ℕ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
    (n : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) :
    (complexDef_331 d e P).coeff n =
      if sumDef_212 n = d ∧ sumDef_172 n = e then P.coeff n else 0 := by
  classical
  unfold complexDef_331
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem eq_of_mvpoly_complex_lem_33 (d e : ℕ)
    (P Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    complexDef_331 d e (P + Q) = complexDef_331 d e P + complexDef_331 d e Q := by
  ext n
  by_cases hc : sumDef_212 n = d ∧ sumDef_172 n = e <;>
    simp [coeff_eq_of_mvpoly_complex_lem_7, hc]

private theorem eq_of_complex_lem_175 (d e : ℕ)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (a : ℂ) :
    complexDef_331 d e (monomial m a) =
      if sumDef_212 m = d ∧ sumDef_172 m = e then monomial m a else 0 := by
  ext n
  rw [coeff_eq_of_mvpoly_complex_lem_7, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : sumDef_212 m = d ∧ sumDef_172 m = e <;> simp [hc]
  · by_cases hc : sumDef_212 m = d ∧ sumDef_172 m = e <;> simp [hc, coeff_monomial, hmn]

private theorem prod_of_complex_lem_10 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (a : ℂ) :
    mvpolyAlgHomComplexDef_3 σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : aux_sym_10374 g M ⊕ aux_sym_10374 g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [mvpolyAlgHomComplexDef_3, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem aux_eq_lem_14681 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) :
    sumDef_212 (m.mapDomain (Sum.map σ σ)) = sumDef_212 m := by
  unfold sumDef_212
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem aux_eq_lem_1992 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) :
    sumDef_172 (m.mapDomain (Sum.map σ σ)) = sumDef_172 m := by
  unfold sumDef_172
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem aux_lem_17862 (g M : ℕ) : mvpolyRingHomComplexDef_5 g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, prod_of_complex_lem_10, eq_of_complex_lem_175, eq_of_complex_lem_175,
      aux_eq_lem_14681, aux_eq_lem_1992]
    split_ifs
    · rw [map_monomial, prod_of_complex_lem_10]
    · simp
  | add p q hp hq =>
    simp only [map_add, eq_of_mvpoly_complex_lem_33, hp, hq]

end aux_sym_5167.aux_sym_6953
