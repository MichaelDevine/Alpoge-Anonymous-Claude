module
public import Proofs.WittSubspace.LogCotangentIntegralAt

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1786
open MvPolynomial

private theorem mvpoly_poly_exists_lem_138 {E : Type} [Field E] {n m : Type}
    (P : m → MvPolynomial n E) (Q : MvPolynomial n E) (q : MvPolynomial m E) :
    ∃ (N : ℕ) (q' : MvPolynomial n E), ∀ (L : Type) [Field L] [Algebra E L] (z : n → L),
      aeval z Q ≠ 0 → aeval z q' = aeval z Q ^ N * aeval (fun l => aeval z (P l) / aeval z Q) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by intro L _ _ z _; simp⟩
  | add p q hp hq =>
    obtain ⟨MatrixLinearNs1202, p', hp⟩ := hp
    obtain ⟨h_matrix_hyp_74, q', hq⟩ := hq
    refine ⟨MatrixLinearNs1202 + h_matrix_hyp_74, p' * Q ^ h_matrix_hyp_74 + q' * Q ^ MatrixLinearNs1202, ?_⟩
    intro L _ _ z hz
    simp only [map_add, map_mul, map_pow, hp L z hz, hq L z hz]
    ring
  | mul_X p l hp =>
    obtain ⟨N, p', hp⟩ := hp
    refine ⟨N + 1, p' * P l, ?_⟩
    intro L _ _ z hz
    simp only [map_mul, aeval_X, hp L z hz]
    field_simp
    ring

def coreArithmeticDef_2378 {K : Type} {r N : ℕ} (ξ : Fin (r + 1) → K) (Y : Fin N → Fin (r + 1) → K) :
    Option (Fin N) × Fin (r + 1) → K
  | (none, l) => ξ l
  | (some j, l) => Y j l

theorem convex_measure_eq_of_measurable_lem_46 {k E K : Type} [Field k] [Field E] [Field K] [Algebra k E] [Algebra.IsAlgebraic k E]
    [Algebra E K] {r N : ℕ} (ξ : Fin (r + 1) → K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (Y : Fin N → Fin (r + 1) → K) (F : IntermediateField k E) (h_diff_hyp_104 : FiniteDimensional k F) :
    ∃ F' : IntermediateField k E, FiniteDimensional k F' ∧ F ≤ F' ∧
      ∀ q : MvPolynomial (Option (Fin N) × Fin (r + 1)) E, aeval (coreArithmeticDef_2378 ξ Y) q ≠ 0 →
        ∃ q₀ : MvPolynomial (Fin (r + 1)) E, aeval ξ q₀ ≠ 0 ∧
          ∀ x : Fin (r + 1) → E, (∀ l, x l ∈ F) → eval x q₀ ≠ 0 → (∀ q', aeval ξ q' = 0 → eval x q' = 0) →
            ∃ x' : Option (Fin N) × Fin (r + 1) → E, (∀ l, x' (none, l) = x l) ∧ (∀ i, x' i ∈ F') ∧
              PolynomialRingsNs808 E (coreArithmeticDef_2378 ξ Y) x' ∧ (∀ i, coreArithmeticDef_2378 ξ Y i ≠ 0 → x' i ≠ 0) ∧ aeval x' q ≠ 0 := by
  classical
  set ζ := coreArithmeticDef_2378 ξ Y
  have h_eq_hyp_7502 : ∀ i, ∃ P Q : MvPolynomial (Fin (r + 1)) E, aeval ξ Q ≠ 0 ∧ ζ i * aeval ξ Q = aeval ξ P := by
    intro i
    have hmem : ζ i ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_range_iff E ξ (ζ i)).1 hmem
    by_cases hb : aeval ξ b = 0
    · exact ⟨0, 1, by simp, by simp [hab, hb]⟩
    · exact ⟨a, b, hb, by rw [hab, div_mul_cancel₀ _ hb]⟩
  choose P₀ Q₀ h_step_hyp_43780 hPQ using h_eq_hyp_7502
  set Q : MvPolynomial (Fin (r + 1)) E := ∏ i, Q₀ i with h_step_hyp_55996
  set P : Option (Fin N) × Fin (r + 1) → MvPolynomial (Fin (r + 1)) E :=
    fun i => P₀ i * ∏ j ∈ Finset.univ.erase i, Q₀ j with h_step_hyp_50862
  have hQ : aeval ξ Q ≠ 0 := by
    rw [h_step_hyp_55996, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h_step_hyp_43780 i
  have hPQ' : ∀ i, aeval ξ (P i) = ζ i * aeval ξ Q := by
    intro i
    simp only [h_step_hyp_50862, h_step_hyp_55996, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval ξ (Q₀ j)) (Finset.mem_univ i), ← mul_assoc, hPQ i]
  have h_le_hyp_5576 : (fun i => aeval ξ (P i) / aeval ξ Q) = ζ := by
    funext i
    rw [hPQ' i, mul_div_cancel_right₀ _ hQ]
  set S : Set E := (⋃ i, ((P i).coeffs : Set E)) ∪ (Q.coeffs : Set E)
  have h_finite_hyp_166 : S.Finite :=
    (Set.finite_iUnion fun i => (P i).coeffs.finite_toSet).union Q.coeffs.finite_toSet
  haveI : Finite S := h_finite_hyp_166.to_subtype
  haveI : FiniteDimensional k F := h_diff_hyp_104
  haveI : FiniteDimensional k (IntermediateField.adjoin k S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F ⊔ IntermediateField.adjoin k S, inferInstance, le_sup_left, fun q hq => ?_⟩
  have h_mem_hyp_232 : ∀ x ∈ S, x ∈ F ⊔ IntermediateField.adjoin k S := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k S ≤ F ⊔ IntermediateField.adjoin k S)
      (IntermediateField.subset_adjoin k S hx)
  have h_le_hyp_14312 : ∀ i, ∀ m ∈ (P i).support, (P i).coeff m ∈ F ⊔ IntermediateField.adjoin k S :=
    fun i m hm => h_mem_hyp_232 _ (Or.inl (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs m (mem_support_iff.1 hm)⟩))
  have h_step_hyp_5140 : ∀ m ∈ Q.support, Q.coeff m ∈ F ⊔ IntermediateField.adjoin k S :=
    fun m hm => h_mem_hyp_232 _ (Or.inr (coeff_mem_coeffs m (mem_support_iff.1 hm)))
  obtain ⟨M, q', hq'⟩ := mvpoly_poly_exists_lem_138 P Q q
  set U := Finset.univ.filter fun i => ζ i ≠ 0
  refine ⟨q' * Q * ∏ i ∈ U, P i, ?_, fun x hxF hxq hrel => ?_⟩
  · rw [map_mul, map_mul, hq' K ξ hQ, h_le_hyp_5576, map_prod (aeval ξ) P U]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) hq) hQ)
      (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    rw [hPQ' i]
    exact mul_ne_zero (Finset.mem_filter.1 hi).2 hQ
  · rw [map_mul, map_mul, map_prod (eval x) P U] at hxq
    have hxQ : eval x Q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have h_ideal_prime_eq_hyp_6 : eval x q' ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have hxP : ∀ i ∈ U, eval x (P i) ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxq)
    have core_arithmetic_eq_lem_15176 : ∀ l, x l ∈ F ⊔ IntermediateField.adjoin k S := fun l =>
      (le_sup_left : F ≤ F ⊔ IntermediateField.adjoin k S) (hxF l)
    have hspec : ∀ R : MvPolynomial (Option (Fin N) × Fin (r + 1)) E, aeval ζ R = 0 →
        aeval (fun i => eval x (P i) / eval x Q) R = 0 := by
      intro R hR
      obtain ⟨M', R', hR'⟩ := mvpoly_poly_exists_lem_138 P Q R
      have h0 : aeval ξ R' = 0 := by rw [hR' K ξ hQ, h_le_hyp_5576, hR, mul_zero]
      have h2 := hR' E x hxQ
      change eval x R' = eval x Q ^ M' * aeval (fun i => eval x (P i) / eval x Q) R at h2
      rw [hrel R' h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hxQ)
    refine ⟨fun i => eval x (P i) / eval x Q, fun l => ?_, fun i => ?_, hspec, fun i hi => ?_, ?_⟩
    · have h0 : aeval ξ (P (none, l) - X l * Q) = 0 := by
        rw [map_sub, map_mul (aeval ξ) (X l) Q, aeval_X, hPQ' (none, l)]
        exact sub_self _
      have h1 := hrel _ h0
      rw [map_sub, map_mul (eval x) (X l) Q, eval_X, sub_eq_zero] at h1
      show eval x (P (none, l)) / eval x Q = x l
      rw [h1, mul_div_cancel_right₀ _ hxQ]
    · exact div_mem (eval_mem (h_le_hyp_14312 i) core_arithmetic_eq_lem_15176) (eval_mem h_step_hyp_5140 core_arithmetic_eq_lem_15176)
    · exact div_ne_zero (hxP i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hxQ
    · have h := hq' E x hxQ
      change eval x q' = eval x Q ^ M * aeval (fun i => eval x (P i) / eval x Q) q at h
      intro h0
      exact h_ideal_prime_eq_hyp_6 (by rw [h, h0, mul_zero])

end Corollaries.LogCotangent.MatrixLinearNs1786
