module
public import Proofs.Derivation.DerivationKaehlerMvpoly7

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (p q : MvPolynomial σ ℤ) :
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

private theorem coeff_sum_le_of_mvpoly_lem_26 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_sum_le_of_mvpoly_lem_11 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_finsupp_lem_6 {η : Type} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    (mvpolyProdDef_11 σ : MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem card_eq_lem_184 : card (aux_sym_10374 g 2) = 4 ^ g := by
  simp only [aux_sym_10374, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem card_lem_63 {η : Type} {b : ℕ} (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    aux_sym_388 (4 ^ g + card (aux_sym_10374 g 2 → aux_sym_10374 g M) * b) (mvpolySumDef_42 (η := η) n) := by
  classical
  unfold mvpolySumDef_42
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, mvpolyProdDef_11]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, card_eq_lem_184, smul_eq_mul, mul_one]
    omega
  · refine (coeff_sum_le_of_mvpoly_lem_26 _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * mvpolyProdDef_11 (η := η) σ).support,
        ((C (n σ) * mvpolyProdDef_11 (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [mvpoly_finsupp_lem_6, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem mvpoly_alg_hom_ne_zero_lem_14 (P : AuxNs3551 g M) {B : ℕ} (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ) (h₂ : sumDef_171 M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (h_step_36334 : auxDef_13019 σ₀)
    (h₀ : (prodDef_72 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.AuxNs73 ℤ), r ≤ card (aux_sym_10374 g 2 → aux_sym_10374 g M) + 1 ∧
      (∀ k, aux_sym_388 (4 ^ g + card (aux_sym_10374 g 2 → aux_sym_10374 g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g)) ∧
      (∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
        aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n)) ∧
      (∀ k, aeval P.auxDef_10981 (ch k) ≠ 0) ∧
      (∀ σ, auxDef_13019 σ → (prodDef_72 M σ).1 ≠ 0 → ∃ k,
        aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1) ∧
      ∃ k₁ k₂, aeval P.auxDef_10981 (ch k₁) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 ∧
        aeval P.auxDef_10981 (ch k₂) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) := by
  classical
  let h_step_36981 : Option {σ : aux_sym_10374 g 2 → aux_sym_10374 g M //
      auxDef_13019 σ ∧ (prodDef_72 M σ).1 ≠ 0} → (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_step_55492 : ∀ o σ, h_step_36981 o σ ≠ 0 → auxDef_13019 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [h_step_36981, hs] at h
  have hnB : ∀ o σ, (h_step_36981 o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [h_step_36981, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', sumDef_171 M (h_step_36981 (some σ')) = (prodDef_72 M σ'.1).1 := by
    intro σ'
    simp [h_step_36981, sumDef_171]
  have hnz : ∀ o, sumDef_171 M (h_step_36981 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : aux_sym_10374 g 2 → aux_sym_10374 g M //
    auxDef_13019 σ ∧ (prodDef_72 M σ).1 ≠ 0})
  refine ⟨_, fun k => mvpolySumDef_42 (h_step_36981 (e.symm k)), ?_, fun k => card_lem_63 _ (hnB _),
    fun k => P.aux_lem_13913 _,
    fun k => ⟨_, h_step_55492 _, P.alg_hom_aeval_eq_lem_17 _⟩, fun k => ?_, fun σ hσ h_step_41279 => ⟨e (some ⟨σ, hσ, h_step_41279⟩), ?_⟩,
    e (some ⟨σ₀, h_step_36334, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.alg_hom_aeval_eq_lem_17]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.alg_hom_aeval_eq_lem_17, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.alg_hom_aeval_eq_lem_17, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.alg_hom_aeval_eq_lem_17]
    rfl

end aux_sym_5167.aux_sym_6953.AuxNs5683
