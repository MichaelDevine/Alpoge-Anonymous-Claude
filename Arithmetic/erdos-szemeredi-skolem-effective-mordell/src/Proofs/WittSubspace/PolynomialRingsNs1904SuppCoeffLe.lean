module
public import Proofs.SchemesCurves.PolynomialRingsNs1904MvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem supp_coeff_le_of_mvpoly_poly_lem_50 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  have e : ∀ r : MvPolynomial σ ℤ, r.support ⊆ p.support ∪ q.support →
      ∑ a ∈ r.support, (r.coeff a).natAbs = ∑ a ∈ p.support ∪ q.support, (r.coeff a).natAbs := by
    intro r hr
    refine Finset.sum_subset hr fun a _ ha => ?_
    rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e p Finset.subset_union_left, e q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem supp_coeff_le_of_mvpoly_poly_lem_92 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_sum_eq_lem_60 {η : Type} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    (mvpolyPolyDef_688 σ : MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem matrix_card_norm_exists_lem : card (CoreArithmeticNs3768 g 2) = 4 ^ g := by
  simp only [CoreArithmeticNs3768, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem witt_subspace_prop_lem_412 {η : Type} {b : ℕ} (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    Bounded2 (4 ^ g + card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) * b) (mvpolyPolyDef_1282 (η := η) n) := by
  classical
  unfold mvpolyPolyDef_1282
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, mvpolyPolyDef_688]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, matrix_card_norm_exists_lem, smul_eq_mul, mul_one]
    omega
  · refine (supp_coeff_le_of_mvpoly_poly_lem_92 _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * mvpolyPolyDef_688 (η := η) σ).support,
        ((C (n σ) * mvpolyPolyDef_688 (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [mvpoly_poly_sum_eq_lem_60, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem mvpoly_poly_weighted_homog_exists_lem_6 (P : PolynomialRingsNs1208 g M) {B : ℕ} (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) (h₂ : sumDef_478 M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (h_step_hyp_41162 : IsCombinatoricsGraphEqPred32 σ₀)
    (h₀ : (IsProdIffPred4 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ), r ≤ card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) + 1 ∧
      (∀ k, Bounded2 (4 ^ g + card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g)) ∧
      (∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ, (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
        aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n)) ∧
      (∀ k, aeval P.wittSubspaceDef_824 (ch k) ≠ 0) ∧
      (∀ σ, IsCombinatoricsGraphEqPred32 σ → (IsProdIffPred4 M σ).1 ≠ 0 → ∃ k,
        aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1) ∧
      ∃ k₁ k₂, aeval P.wittSubspaceDef_824 (ch k₁) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 ∧
        aeval P.wittSubspaceDef_824 (ch k₂) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) := by
  classical
  let h_step_hyp_41908 : Option {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M //
      IsCombinatoricsGraphEqPred32 σ ∧ (IsProdIffPred4 M σ).1 ≠ 0} → (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_ne_zero_hyp_2056 : ∀ o σ, h_step_hyp_41908 o σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [h_step_hyp_41908, hs] at h
  have hnB : ∀ o σ, (h_step_hyp_41908 o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [h_step_hyp_41908, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', sumDef_478 M (h_step_hyp_41908 (some σ')) = (IsProdIffPred4 M σ'.1).1 := by
    intro σ'
    simp [h_step_hyp_41908, sumDef_478]
  have hnz : ∀ o, sumDef_478 M (h_step_hyp_41908 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M //
    IsCombinatoricsGraphEqPred32 σ ∧ (IsProdIffPred4 M σ).1 ≠ 0})
  refine ⟨_, fun k => mvpolyPolyDef_1282 (h_step_hyp_41908 (e.symm k)), ?_, fun k => witt_subspace_prop_lem_412 _ (hnB _),
    fun k => P.witt_subspace_prop_lem_420 _,
    fun k => ⟨_, h_ne_zero_hyp_2056 _, P.witt_subspace_prop_lem_818 _⟩, fun k => ?_, fun σ hσ h_le_hyp_11494 => ⟨e (some ⟨σ, hσ, h_le_hyp_11494⟩), ?_⟩,
    e (some ⟨σ₀, h_step_hyp_41162, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.witt_subspace_prop_lem_818]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.witt_subspace_prop_lem_818, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.witt_subspace_prop_lem_818, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.witt_subspace_prop_lem_818]
    rfl

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
