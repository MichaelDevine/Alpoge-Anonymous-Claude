module
public import Proofs.PolynomialRings.ArtinGaloisNs1372PolynomialRingsEq
public import Proofs.ArtinGalois.MatrixLinearNs1786MvpolyPolyExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1372
open MvPolynomial MatrixLinearNs1786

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

private theorem artin_galois_eq_of_mvpoly_poly_lem_342 {k E n : Type} [Field k] [Field E] [Algebra k E] (σ : E ≃ₐ[k] E)
    (R : MvPolynomial n E) (hR : ∀ m, σ (R.coeff m) = R.coeff m) (x : n → E) :
    σ (eval x R) = eval (fun l => σ (x l)) R := by
  simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, hR]

theorem artin_galois_prop_lem_918 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.CoreArithmeticNs62 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) (h_step_hyp_59752 : ξ o = 1)
    (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {N : ℕ} (Y : Fin N → Fin (S.r + 1) → K)
    {S₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (Y j l) = Y j l)
    (F : IntermediateField S.k S.E) (hF : FiniteDimensional S.k F) :
    ∃ F' : IntermediateField S.k S.E, FiniteDimensional S.k F' ∧
      ∀ q : MvPolynomial (Option (Fin N) × Fin (S.r + 1)) S.E, aeval (coreArithmeticDef_2378 ξ Y) q ≠ 0 →
        ∃ q₀ : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q₀ ≠ 0 ∧
          ∀ (p : S.G.CoreArithmeticNs62 S.E) (x : Fin (S.r + 1) → S.E), p.ConvexMeasureNs74 x → x o = 1 →
            (∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0) →
            (∀ σ ∈ F.fixingSubgroup, S.arithmeticAction σ p - p ∈ S₀) → eval x q₀ ≠ 0 →
            ∃ x' : Option (Fin N) × Fin (S.r + 1) → S.E, (∀ l, x' (none, l) = x l) ∧
              (∀ j l, x' (some j, l) ∈ F') ∧ PolynomialRingsNs808 S.E (coreArithmeticDef_2378 ξ Y) x' ∧
              (∀ i, coreArithmeticDef_2378 ξ Y i ≠ 0 → x' i ≠ 0) ∧ aeval x' q ≠ 0 := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : IsGalois S.k S.E := {}
  set ζ := coreArithmeticDef_2378 ξ Y
  have h_eq_hyp_7502 : ∀ i, ∃ Pi idealDef_250 : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ idealDef_250 ≠ 0 ∧ ζ i * aeval ξ idealDef_250 = aeval ξ Pi := by
    intro i
    have hmem : ζ i ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ (ζ i)).1 hmem
    by_cases hb : aeval ξ b = 0
    · exact ⟨0, 1, by simp, by simp [hab, hb]⟩
    · exact ⟨a, b, hb, by rw [hab, div_mul_cancel₀ _ hb]⟩
  choose P₀ Q₀ h_step_hyp_43780 hPQ using h_eq_hyp_7502
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := ∏ i, Q₀ i with h_step_hyp_55996
  set MatrixLinearNs1132 : Option (Fin N) × Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun i => P₀ i * ∏ j ∈ Finset.univ.erase i, Q₀ j with h_step_hyp_50862
  have hQ : aeval ξ Q ≠ 0 := by
    rw [h_step_hyp_55996, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h_step_hyp_43780 i
  have hPQ' : ∀ i, aeval ξ (MatrixLinearNs1132 i) = ζ i * aeval ξ Q := by
    intro i
    simp only [h_step_hyp_50862, h_step_hyp_55996, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval ξ (Q₀ j)) (Finset.mem_univ i), ← mul_assoc, hPQ i]
  have h_le_hyp_5576 : (fun i => aeval ξ (MatrixLinearNs1132 i) / aeval ξ Q) = ζ := by
    funext i
    rw [hPQ' i, mul_div_cancel_right₀ _ hQ]
  set Sc : Set S.E := (⋃ i, ((MatrixLinearNs1132 i).coeffs : Set S.E)) ∪ (Q.coeffs : Set S.E)
  have h_finite_hyp_166 : Sc.Finite :=
    (Set.finite_iUnion fun i => (MatrixLinearNs1132 i).coeffs.finite_toSet).union Q.coeffs.finite_toSet
  haveI : Finite Sc := h_finite_hyp_166.to_subtype
  haveI : FiniteDimensional S.k F := hF
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k Sc) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set F' := F ⊔ IntermediateField.adjoin S.k Sc with hF'
  refine ⟨F', inferInstance, fun q hq => ?_⟩
  have h_mem_hyp_232 : ∀ x ∈ Sc, x ∈ F' := fun x hx =>
    (le_sup_right : IntermediateField.adjoin S.k Sc ≤ F') (IntermediateField.subset_adjoin S.k Sc hx)
  have h_step_hyp_54798 : ∀ i m, (MatrixLinearNs1132 i).coeff m ∈ F' := by
    intro i m
    by_cases hm : m ∈ (MatrixLinearNs1132 i).support
    · exact h_mem_hyp_232 _ (Or.inl (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs m (mem_support_iff.1 hm)⟩))
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  have h_eq_hyp_6320 : ∀ m, Q.coeff m ∈ F' := by
    intro m
    by_cases hm : m ∈ Q.support
    · exact h_mem_hyp_232 _ (Or.inr (coeff_mem_coeffs m (mem_support_iff.1 hm)))
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  obtain ⟨M, q', hq'⟩ := mvpoly_poly_exists_lem_138 MatrixLinearNs1132 Q q
  set U := Finset.univ.filter fun i => ζ i ≠ 0
  refine ⟨q' * Q * ∏ i ∈ U, MatrixLinearNs1132 i, ?_, fun p x hpx hxo hrel h_mem_hyp_3500 hxq => ?_⟩
  · rw [map_mul, map_mul, hq' K ξ hQ, h_le_hyp_5576, map_prod (aeval ξ) MatrixLinearNs1132 U]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) hq) hQ)
      (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    rw [hPQ' i]
    exact mul_ne_zero (Finset.mem_filter.1 hi).2 hQ
  · rw [map_mul, map_mul, map_prod (eval x) MatrixLinearNs1132 U] at hxq
    have hxQ : eval x Q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have h_ideal_prime_eq_hyp_6 : eval x q' ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have hxP : ∀ i ∈ U, eval x (MatrixLinearNs1132 i) ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxq)
    have hspec : ∀ R : MvPolynomial (Option (Fin N) × Fin (S.r + 1)) S.E, aeval ζ R = 0 →
        aeval (fun i => eval x (MatrixLinearNs1132 i) / eval x Q) R = 0 := by
      intro R hR
      obtain ⟨M', R', hR'⟩ := mvpoly_poly_exists_lem_138 MatrixLinearNs1132 Q R
      have h0 : aeval ξ R' = 0 := by rw [hR' K ξ hQ, h_le_hyp_5576, hR, mul_zero]
      have h2 := hR' S.E x hxQ
      change eval x R' = eval x Q ^ M' * aeval (fun i => eval x (MatrixLinearNs1132 i) / eval x Q) R at h2
      rw [hrel R' h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hxQ)
    refine ⟨fun i => eval x (MatrixLinearNs1132 i) / eval x Q, fun l => ?_, fun j l => ?_, hspec, fun i hi => ?_, ?_⟩
    · have h0 : aeval ξ (MatrixLinearNs1132 (none, l) - X l * Q) = 0 := by
        rw [map_sub, map_mul (aeval ξ) (X l) Q, aeval_X, hPQ' (none, l)]
        exact sub_self _
      have h1 := hrel _ h0
      rw [map_sub, map_mul (eval x) (X l) Q, eval_X, sub_eq_zero] at h1
      show eval x (MatrixLinearNs1132 (none, l)) / eval x Q = x l
      rw [h1, mul_div_cancel_right₀ _ hxQ]
    · suffices h : eval x (MatrixLinearNs1132 (some j, l)) / eval x Q ∈ IntermediateField.fixedField F'.fixingSubgroup by
        rwa [InfiniteGalois.fixedField_fixingSubgroup] at h
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hfix : ∀ R : MvPolynomial (Fin (S.r + 1)) S.E, (∀ m, R.coeff m ∈ F') → ∀ m, σ (R.coeff m) = R.coeff m :=
        fun R hR m => (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ _ (hR m)
      have h_le_hyp_18 : σ ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff F σ).2 fun y hy =>
        (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ y ((le_sup_left : F ≤ F') hy)
      obtain ⟨τ, hτ, h_step_hyp_7322⟩ := hY _ (h_mem_hyp_3500 σ h_le_hyp_18)
      have hy : (p + (S.arithmeticAction σ p - p)).ConvexMeasureNs74 fun l => σ (x l) := by
        rw [show p + (S.arithmeticAction σ p - p) = S.arithmeticAction σ p by abel]
        exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hpx
      have hζ : ζ (some j, l) = aeval ξ (MatrixLinearNs1132 (some j, l)) / aeval ξ Q := (congrFun h_le_hyp_5576 _).symm
      have h_step_hyp_342 : eval (fun l => σ (x l)) Q ≠ 0 := by
        rw [← artin_galois_eq_of_mvpoly_poly_lem_342 σ Q (hfix Q h_eq_hyp_6320) x]
        exact (map_ne_zero σ).2 hxQ
      have key := polynomial_rings_prop_of_mvpoly_poly_lem_448 S h_step_hyp_44974 h_step_hyp_59752 τ hτ (a := MatrixLinearNs1132 (some j, l)) (b := Q)
        (by rw [← hζ]; exact h_step_hyp_7322 j l) hpx hrel hy (by simp [hxo]) hxQ h_step_hyp_342
      rw [map_div₀, artin_galois_eq_of_mvpoly_poly_lem_342 σ _ (hfix _ (h_step_hyp_54798 _)) x, artin_galois_eq_of_mvpoly_poly_lem_342 σ Q (hfix Q h_eq_hyp_6320) x]
      exact key.symm
    · exact div_ne_zero (hxP i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hxQ
    · have h := hq' S.E x hxQ
      change eval x q' = eval x Q ^ M * aeval (fun i => eval x (MatrixLinearNs1132 i) / eval x Q) q at h
      intro h0
      exact h_ideal_prime_eq_hyp_6 (by rw [h, h0, mul_zero])

end Corollaries.LogCotangent.ArtinGaloisNs1372
