module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebraEq
public import Proofs.IntermediateField.IntermediateFieldMvpolyFinsetNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3120
open MvPolynomial AuxNs4455

private theorem mvpoly_aeval_ne_zero_lem_20 {E : Type} [Field E] {n m : Type}
    (P : m → MvPolynomial n E) (Q : MvPolynomial n E) (q : MvPolynomial m E) :
    ∃ (N : ℕ) (q' : MvPolynomial n E), ∀ (L : Type) [Field L] [Algebra E L] (z : n → L),
      aeval z Q ≠ 0 → aeval z q' = aeval z Q ^ N * aeval (fun l => aeval z (P l) / aeval z Q) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by intro L _ _ z _; simp⟩
  | add p q hp hq =>
    obtain ⟨aux_sym_4689, p', hp⟩ := hp
    obtain ⟨h_step_54453, q', hq⟩ := hq
    refine ⟨aux_sym_4689 + h_step_54453, p' * Q ^ h_step_54453 + q' * Q ^ aux_sym_4689, ?_⟩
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

private theorem eval_eq_of_mvpoly_alg_hom_lem_3 {k E n : Type} [Field k] [Field E] [Algebra k E] (σ : E ≃ₐ[k] E)
    (R : MvPolynomial n E) (hR : ∀ m, σ (R.coeff m) = R.coeff m) (x : n → E) :
    σ (eval x R) = eval (fun l => σ (x l)) R := by
  simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, hR]

theorem galois_intermediate_field_ne_zero_of_alg_hom_lem (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.AuxStruct13 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_step_39708 : P.AuxNs346 ξ) (h_step_52872 : ξ o = 1)
    (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {N : ℕ} (Y : Fin N → Fin (S.r + 1) → K)
    {S₀ : AddSubgroup (S.G.AuxStruct13 S.E)}
    (hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (Y j l) = Y j l)
    (F : IntermediateField S.k S.E) (hF : FiniteDimensional S.k F) :
    ∃ F' : IntermediateField S.k S.E, FiniteDimensional S.k F' ∧
      ∀ q : MvPolynomial (Option (Fin N) × Fin (S.r + 1)) S.E, aeval (aux_sym_9001 ξ Y) q ≠ 0 →
        ∃ q₀ : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q₀ ≠ 0 ∧
          ∀ (p : S.G.AuxStruct13 S.E) (x : Fin (S.r + 1) → S.E), p.AuxNs346 x → x o = 1 →
            (∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0) →
            (∀ σ ∈ F.fixingSubgroup, S.aux_sym_47 σ p - p ∈ S₀) → eval x q₀ ≠ 0 →
            ∃ x' : Option (Fin N) × Fin (S.r + 1) → S.E, (∀ l, x' (none, l) = x l) ∧
              (∀ j l, x' (some j, l) ∈ F') ∧ AuxNs2546 S.E (aux_sym_9001 ξ Y) x' ∧
              (∀ i, aux_sym_9001 ξ Y i ≠ 0 → x' i ≠ 0) ∧ aeval x' q ≠ 0 := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : IsGalois S.k S.E := {}
  set ζ := aux_sym_9001 ξ Y
  have h_step_43002 : ∀ i, ∃ Pi aux_sym_8813 : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ aux_sym_8813 ≠ 0 ∧ ζ i * aeval ξ aux_sym_8813 = aeval ξ Pi := by
    intro i
    have hmem : ζ i ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ (ζ i)).1 hmem
    by_cases hb : aeval ξ b = 0
    · exact ⟨0, 1, by simp, by simp [hab, hb]⟩
    · exact ⟨a, b, hb, by rw [hab, div_mul_cancel₀ _ hb]⟩
  choose P₀ Q₀ h_step_38679 hPQ using h_step_43002
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := ∏ i, Q₀ i with h_step_49587
  set aux_sym_4373 : Option (Fin N) × Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun i => P₀ i * ∏ j ∈ Finset.univ.erase i, Q₀ j with h_step_45036
  have hQ : aeval ξ Q ≠ 0 := by
    rw [h_step_49587, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h_step_38679 i
  have hPQ' : ∀ i, aeval ξ (aux_sym_4373 i) = ζ i * aeval ξ Q := by
    intro i
    simp only [h_step_45036, h_step_49587, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval ξ (Q₀ j)) (Finset.mem_univ i), ← mul_assoc, hPQ i]
  have h_step_20015 : (fun i => aeval ξ (aux_sym_4373 i) / aeval ξ Q) = ζ := by
    funext i
    rw [hPQ' i, mul_div_cancel_right₀ _ hQ]
  set Sc : Set S.E := (⋃ i, ((aux_sym_4373 i).coeffs : Set S.E)) ∪ (Q.coeffs : Set S.E)
  have h_step_39743 : Sc.Finite :=
    (Set.finite_iUnion fun i => (aux_sym_4373 i).coeffs.finite_toSet).union Q.coeffs.finite_toSet
  haveI : Finite Sc := h_step_39743.to_subtype
  haveI : FiniteDimensional S.k F := hF
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k Sc) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set F' := F ⊔ IntermediateField.adjoin S.k Sc with hF'
  refine ⟨F', inferInstance, fun q hq => ?_⟩
  have h_step_2522 : ∀ x ∈ Sc, x ∈ F' := fun x hx =>
    (le_sup_right : IntermediateField.adjoin S.k Sc ≤ F') (IntermediateField.subset_adjoin S.k Sc hx)
  have h_step_48520 : ∀ i m, (aux_sym_4373 i).coeff m ∈ F' := by
    intro i m
    by_cases hm : m ∈ (aux_sym_4373 i).support
    · exact h_step_2522 _ (Or.inl (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs m (mem_support_iff.1 hm)⟩))
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  have h_step_36346 : ∀ m, Q.coeff m ∈ F' := by
    intro m
    by_cases hm : m ∈ Q.support
    · exact h_step_2522 _ (Or.inr (coeff_mem_coeffs m (mem_support_iff.1 hm)))
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  obtain ⟨M, q', hq'⟩ := mvpoly_aeval_ne_zero_lem_20 aux_sym_4373 Q q
  set U := Finset.univ.filter fun i => ζ i ≠ 0
  refine ⟨q' * Q * ∏ i ∈ U, aux_sym_4373 i, ?_, fun p x hpx hxo hrel h_step_45299 hxq => ?_⟩
  · rw [map_mul, map_mul, hq' K ξ hQ, h_step_20015, map_prod (aeval ξ) aux_sym_4373 U]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) hq) hQ)
      (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    rw [hPQ' i]
    exact mul_ne_zero (Finset.mem_filter.1 hi).2 hQ
  · rw [map_mul, map_mul, map_prod (eval x) aux_sym_4373 U] at hxq
    have hxQ : eval x Q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have h_step_36770 : eval x q' ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have hxP : ∀ i ∈ U, eval x (aux_sym_4373 i) ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxq)
    have hspec : ∀ R : MvPolynomial (Option (Fin N) × Fin (S.r + 1)) S.E, aeval ζ R = 0 →
        aeval (fun i => eval x (aux_sym_4373 i) / eval x Q) R = 0 := by
      intro R hR
      obtain ⟨M', R', hR'⟩ := mvpoly_aeval_ne_zero_lem_20 aux_sym_4373 Q R
      have h0 : aeval ξ R' = 0 := by rw [hR' K ξ hQ, h_step_20015, hR, mul_zero]
      have h2 := hR' S.E x hxQ
      change eval x R' = eval x Q ^ M' * aeval (fun i => eval x (aux_sym_4373 i) / eval x Q) R at h2
      rw [hrel R' h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hxQ)
    refine ⟨fun i => eval x (aux_sym_4373 i) / eval x Q, fun l => ?_, fun j l => ?_, hspec, fun i hi => ?_, ?_⟩
    · have h0 : aeval ξ (aux_sym_4373 (none, l) - X l * Q) = 0 := by
        rw [map_sub, map_mul (aeval ξ) (X l) Q, aeval_X, hPQ' (none, l)]
        exact sub_self _
      have h1 := hrel _ h0
      rw [map_sub, map_mul (eval x) (X l) Q, eval_X, sub_eq_zero] at h1
      show eval x (aux_sym_4373 (none, l)) / eval x Q = x l
      rw [h1, mul_div_cancel_right₀ _ hxQ]
    · suffices h : eval x (aux_sym_4373 (some j, l)) / eval x Q ∈ IntermediateField.fixedField F'.fixingSubgroup by
        rwa [InfiniteGalois.fixedField_fixingSubgroup] at h
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hfix : ∀ R : MvPolynomial (Fin (S.r + 1)) S.E, (∀ m, R.coeff m ∈ F') → ∀ m, σ (R.coeff m) = R.coeff m :=
        fun R hR m => (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ _ (hR m)
      have h_step_119 : σ ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff F σ).2 fun y hy =>
        (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ y ((le_sup_left : F ≤ F') hy)
      obtain ⟨τ, hτ, h_step_6416⟩ := hY _ (h_step_45299 σ h_step_119)
      have hy : (p + (S.aux_sym_47 σ p - p)).AuxNs346 fun l => σ (x l) := by
        rw [show p + (S.aux_sym_47 σ p - p) = S.aux_sym_47 σ p by abel]
        exact S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hpx
      have hζ : ζ (some j, l) = aeval ξ (aux_sym_4373 (some j, l)) / aeval ξ Q := (congrFun h_step_20015 _).symm
      have h_step_270 : eval (fun l => σ (x l)) Q ≠ 0 := by
        rw [← eval_eq_of_mvpoly_alg_hom_lem_3 σ Q (hfix Q h_step_36346) x]
        exact (map_ne_zero σ).2 hxQ
      have key := eval_eq_of_mvpoly_alg_hom_lem_2 S h_step_39708 h_step_52872 τ hτ (a := aux_sym_4373 (some j, l)) (b := Q)
        (by rw [← hζ]; exact h_step_6416 j l) hpx hrel hy (by simp [hxo]) hxQ h_step_270
      rw [map_div₀, eval_eq_of_mvpoly_alg_hom_lem_3 σ _ (hfix _ (h_step_48520 _)) x, eval_eq_of_mvpoly_alg_hom_lem_3 σ Q (hfix Q h_step_36346) x]
      exact key.symm
    · exact div_ne_zero (hxP i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hxQ
    · have h := hq' S.E x hxQ
      change eval x q' = eval x Q ^ M * aeval (fun i => eval x (aux_sym_4373 i) / eval x Q) q at h
      intro h0
      exact h_step_36770 (by rw [h, h0, mul_zero])

end AuxNs3019.AuxNs3294.AuxNs3120
