module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem coeff_eq_of_mvpoly_poly_lem_372 (d e : ℕ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
    (n : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) :
    (mvpolyPolyMvpolyDef_232 d e P).coeff n =
      if sumDef_572 n = d ∧ mvpolyPolySumDef_80 n = e then P.coeff n else 0 := by
  classical
  unfold mvpolyPolyMvpolyDef_232
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_998 (d e : ℕ)
    (P Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    mvpolyPolyMvpolyDef_232 d e (P + Q) = mvpolyPolyMvpolyDef_232 d e P + mvpolyPolyMvpolyDef_232 d e Q := by
  ext n
  by_cases hc : sumDef_572 n = d ∧ mvpolyPolySumDef_80 n = e <;>
    simp [coeff_eq_of_mvpoly_poly_lem_372, hc]

private theorem polynomial_rings_eq_lem_1088 (d e : ℕ)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (a : ℂ) :
    mvpolyPolyMvpolyDef_232 d e (monomial m a) =
      if sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e then monomial m a else 0 := by
  ext n
  rw [coeff_eq_of_mvpoly_poly_lem_372, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e <;> simp [hc]
  · by_cases hc : sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e <;> simp [hc, coeff_monomial, hmn]

private theorem polynomial_rings_eq_lem_4070 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (a : ℂ) :
    mvpolyPolyDef_406 σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [mvpolyPolyDef_406, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem polynomial_rings_eq_lem_6580 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) :
    sumDef_572 (m.mapDomain (Sum.map σ σ)) = sumDef_572 m := by
  unfold sumDef_572
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem polynomial_rings_eq_lem_796 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) :
    mvpolyPolySumDef_80 (m.mapDomain (Sum.map σ σ)) = mvpolyPolySumDef_80 m := by
  unfold mvpolyPolySumDef_80
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem mvpoly_poly_abs_eq_lem_38 (g M : ℕ) : IsMvpolyPolyEqPred98 g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, polynomial_rings_eq_lem_4070, polynomial_rings_eq_lem_1088, polynomial_rings_eq_lem_1088,
      polynomial_rings_eq_lem_6580, polynomial_rings_eq_lem_796]
    split_ifs
    · rw [map_monomial, polynomial_rings_eq_lem_4070]
    · simp
  | add p q hp hq =>
    simp only [map_add, polynomial_rings_eq_of_mvpoly_poly_lem_998, hp, hq]

end Arithmetic2.AbelianHeights
