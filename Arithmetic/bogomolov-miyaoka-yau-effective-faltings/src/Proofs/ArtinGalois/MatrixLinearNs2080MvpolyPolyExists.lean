module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs2080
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

theorem artin_galois_finite_lem_84 {k E C K : Type} [Field k] [Field E] [Field C] [Field K] [Algebra k E]
    [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra E K] [Algebra C K] [IsScalarTower E C K] {n m : Type}
    [Finite m] (ξ : n → K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (y : m → C)
    (F : IntermediateField k E) (h_diff_hyp_104 : FiniteDimensional k F) (hF : IsMvpolyPolyExistsPred158 F ξ) :
    ∃ F' : IntermediateField k E, FiniteDimensional k F' ∧ IsMvpolyPolyExistsPred158 F' y := by
  classical
  haveI := Fintype.ofFinite m
  set y' : m → K := algebraMap C K ∘ y with hy'
  have h_eq_hyp_7502 : ∀ l, ∃ P Q : MvPolynomial n E, aeval ξ Q ≠ 0 ∧ y' l * aeval ξ Q = aeval ξ P := by
    intro l
    have hmem : y' l ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff E ξ (y' l)).1 hmem
    by_cases hs : aeval ξ s = 0
    · exact ⟨0, 1, by simp, by simp [hrs, hs]⟩
    · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose P₀ Q₀ h_step_hyp_43780 hPQ using h_eq_hyp_7502
  set Q : MvPolynomial n E := ∏ l, Q₀ l with h_step_hyp_55996
  set P : m → MvPolynomial n E := fun l => P₀ l * ∏ j ∈ Finset.univ.erase l, Q₀ j with h_step_hyp_50862
  have hQ : aeval ξ Q ≠ 0 := by
    rw [h_step_hyp_55996, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h_step_hyp_43780 l
  have h_step_hyp_56252 : (fun l => aeval ξ (P l) / aeval ξ Q) = y' := by
    funext l
    rw [div_eq_iff hQ]
    simp only [h_step_hyp_50862, h_step_hyp_55996, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval ξ (Q₀ j)) (Finset.mem_univ l), ← mul_assoc,
      hPQ l]
  have zmodDef_48 : ∀ q : MvPolynomial m E, aeval y' q = algebraMap C K (aeval y q) := fun q => by
    rw [hy', aeval_algebraMap_apply]
  set S : Set E := (⋃ l, ((P l).coeffs : Set E)) ∪ (Q.coeffs : Set E)
  have h_finite_hyp_166 : S.Finite :=
    (Set.finite_iUnion fun l => (P l).coeffs.finite_toSet).union Q.coeffs.finite_toSet
  haveI : Finite S := h_finite_hyp_166.to_subtype
  haveI : FiniteDimensional k F := h_diff_hyp_104
  haveI : FiniteDimensional k (IntermediateField.adjoin k S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F ⊔ IntermediateField.adjoin k S, inferInstance, ?_⟩
  have h_mem_hyp_232 : ∀ x ∈ S, x ∈ F ⊔ IntermediateField.adjoin k S := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k S ≤ F ⊔ IntermediateField.adjoin k S)
      (IntermediateField.subset_adjoin k S hx)
  have h_le_hyp_14312 : ∀ l, ∀ i ∈ (P l).support, (P l).coeff i ∈ F ⊔ IntermediateField.adjoin k S :=
    fun l i hi => h_mem_hyp_232 _ (Or.inl (Set.mem_iUnion.2 ⟨l, coeff_mem_coeffs i (mem_support_iff.1 hi)⟩))
  have h_step_hyp_5140 : ∀ i ∈ Q.support, Q.coeff i ∈ F ⊔ IntermediateField.adjoin k S :=
    fun i hi => h_mem_hyp_232 _ (Or.inr (coeff_mem_coeffs i (mem_support_iff.1 hi)))
  unfold IsMvpolyPolyExistsPred158 at hF ⊢
  intro q hq
  obtain ⟨N, q', hq'⟩ := mvpoly_poly_exists_lem_138 P Q q
  have h_mem_hyp_992 : aeval ξ (q' * Q) ≠ 0 := by
    rw [map_mul, hq' K ξ hQ, h_step_hyp_56252, zmodDef_48]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) ((map_ne_zero _).2 hq)) hQ
  obtain ⟨x, hxF, hxq, hrel⟩ := hF _ h_mem_hyp_992
  rw [map_mul] at hxq
  have hxQ : eval x Q ≠ 0 := right_ne_zero_of_mul hxq
  have core_arithmetic_eq_lem_15176 : ∀ i, x i ∈ F ⊔ IntermediateField.adjoin k S := fun i =>
    (le_sup_left : F ≤ F ⊔ IntermediateField.adjoin k S) (hxF i)
  refine ⟨fun l => eval x (P l) / eval x Q, fun l => ?_, ?_, fun r hr => ?_⟩
  · exact div_mem (eval_mem (h_le_hyp_14312 l) core_arithmetic_eq_lem_15176) (eval_mem h_step_hyp_5140 core_arithmetic_eq_lem_15176)
  · have h := hq' E x hxQ
    change eval x q' = eval x Q ^ N * eval (fun l => eval x (P l) / eval x Q) q at h
    intro h0
    apply left_ne_zero_of_mul hxq
    rw [h, h0, mul_zero]
  · obtain ⟨N', r', hr'⟩ := mvpoly_poly_exists_lem_138 P Q r
    have h0 : aeval ξ r' = 0 := by rw [hr' K ξ hQ, h_step_hyp_56252, zmodDef_48, hr, map_zero, mul_zero]
    have h2 := hr' E x hxQ
    change eval x r' = eval x Q ^ N' * eval (fun l => eval x (P l) / eval x Q) r at h2
    rw [hrel r' h0] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hxQ)

end Corollaries.LogCotangent.MatrixLinearNs2080
