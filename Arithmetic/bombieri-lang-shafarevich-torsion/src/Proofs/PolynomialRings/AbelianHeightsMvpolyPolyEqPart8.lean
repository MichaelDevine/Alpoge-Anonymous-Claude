module

public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma mvpoly_poly_eq_lem_2472 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) :
    Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
      (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
        MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) := by
  cases x <;> rfl

private lemma polynomial_rings_eq_lem_4070 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (a : ℂ) :
    mvpolyPolyDef_406 σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * ∏ x ∈ m.support, Sum.elim ε ε x ^ m x) := by
  rw [mvpolyPolyDef_406, aeval_monomial]
  simp only [mvpoly_poly_eq_lem_2472, mul_pow, ← C_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod, C_mul, algebraMap_eq]
  ring

private lemma coeff_sum_mem_of_inj_lem {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : α →₀ ℕ}
    (hm : m ∈ S) : (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff (m.mapDomain f) = c m := by
  rw [coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, ite_eq_left_iff]
    exact fun h => absurd rfl h
  · intro n _ hn
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (Finsupp.mapDomain_injective hf h) hn
  · exact fun h => absurd hm h

private lemma coeff_sum_eq_zero_lem_14 {α β : Type*} [DecidableEq β] {f : α → β}
    (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : β →₀ ℕ}
    (hm : m ∉ S.image (Finsupp.mapDomain f)) :
    (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd (Finset.mem_image.2 ⟨n, hn, h⟩) hm

public theorem inj_eq_lem_40 : IsMatrixLinearLtPred44 := by
  intro g M hM hfin h_step_hyp_57022 φ k hk hφ σ hσ P A v
  classical
  have hf : Function.Injective (Sum.map σ σ) :=
    Sum.map_injective.2 ⟨σ.injective, σ.injective⟩
  have hQ : mvpolyPolyDef_406 σ (IsSumLtPred22 M k) (P.map (φ : ℂ →+* ℂ)) =
      ∑ m ∈ P.support, monomial (m.mapDomain (Sum.map σ σ))
        (φ (P.coeff m) *
          ∏ x ∈ m.support, Sum.elim (IsSumLtPred22 M k) (IsSumLtPred22 M k) x ^ m x) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, map_monomial, polynomial_rings_eq_lem_4070]
    rfl
  unfold mvpolyPolyDef_1262
  rw [hQ, map_sum]
  rw [Finset.sum_subset (s₂ := P.support.image (Finsupp.mapDomain (Sum.map σ σ)))]
  · rw [Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_sum_mem_of_inj_lem hf _ _ hm, map_mul,
      h_step_hyp_57022 hfin φ k hk hφ σ hσ m A v, mul_assoc]
  · intro m hm
    by_contra h
    exact (mem_support_iff.1 hm) (coeff_sum_eq_zero_lem_14 _ _ h)
  · intro m _ hm
    rw [notMem_support_iff.1 hm, zero_mul]

end Arithmetic2.AbelianHeights
