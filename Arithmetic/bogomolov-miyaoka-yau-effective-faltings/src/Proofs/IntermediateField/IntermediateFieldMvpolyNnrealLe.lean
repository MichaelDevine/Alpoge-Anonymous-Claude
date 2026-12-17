import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section h_step_27652

variable {K : Type} [Field K] {σ : Type}

theorem sum_le_of_mvpoly_lem_2 {V : ValuationSubring K} {γ : V.ValueGroup}
    {P : (σ →₀ ℕ) → MvPolynomial σ K} {φ : MvPolynomial σ K} (h : φ ∈ aux_sym_208 V γ (Set.range P)) :
    ∃ c : (σ →₀ ℕ) →₀ K, (∀ β, V.valuation (c β) ≤ γ) ∧ φ = c.sum fun β a => a • P β := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨a, _, ⟨β, rfl⟩, ha, rfl⟩ := h
    refine ⟨Finsupp.single β a, fun β' => ?_, by simp [Finsupp.sum_single_index]⟩
    rw [Finsupp.single_apply]
    split_ifs <;> simp [ha]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    refine ⟨c + c', fun β => ?_, ?_⟩
    · simpa using V.valuation.map_add_le (hc β) (hc' β)
    · rw [Finsupp.sum_add_index' (h := fun β a => a • P β) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)]
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    refine ⟨-c, fun β => by simpa using hc β, ?_⟩
    rw [Finsupp.sum_neg_index (h := fun β a => a • P β) (fun _ => zero_smul _ _)]
    simp [Finsupp.sum, neg_smul, Finset.sum_neg_distrib]

theorem coeff_sum_eq_of_mvpoly_lem_60 (o : aux_sym_1238 σ) {P : (σ →₀ ℕ) → MvPolynomial σ K}
    (h1 : ∀ β d, (P β).coeff d ≠ 0 → o.toSyn d ≤ o.toSyn β) (h2 : ∀ β, (P β).coeff β ≠ 0)
    (c : (σ →₀ ℕ) →₀ K) (α : σ →₀ ℕ)
    (hα : ∀ β, α ≺[o] β → (c.sum fun β a => a • P β).coeff β = 0) :
    (c.sum fun β a => a • P β).coeff α = c α * (P α).coeff α := by
  have hcoeff : ∀ d, (c.sum fun β a => a • P β).coeff d =
      ∑ β ∈ c.support, c β * (P β).coeff d := by
    intro d
    simp [Finsupp.sum]
  have hle : ∀ β ∈ c.support, o.toSyn β ≤ o.toSyn α := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨β₀, hβ₀, hlt⟩ := aux_sym_8036
    obtain ⟨β₁, hβ₁, hmax⟩ := c.support.exists_max_image o.toSyn ⟨β₀, hβ₀⟩
    have hz := hα β₁ (lt_of_lt_of_le hlt (hmax β₀ hβ₀))
    rw [hcoeff, Finset.sum_eq_single β₁] at hz
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hβ₁) (h2 β₁) hz
    · intro β hβ aux_sym_8036
      have h0 : (P β).coeff β₁ = 0 := by
        by_contra h
        exact aux_sym_8036 (o.toSyn.injective (le_antisymm (hmax β hβ) (h1 β β₁ h)))
      rw [h0, mul_zero]
    · intro h
      exact absurd hβ₁ h
  rw [hcoeff, Finset.sum_eq_single α]
  · intro β hβ aux_sym_8036
    have h0 : (P β).coeff α = 0 := by
      by_contra h
      exact aux_sym_8036 (o.toSyn.injective (le_antisymm (hle β hβ) (h1 β α h)))
    rw [h0, mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype σ]

theorem coeff_finsupp_eq_lem_6 (e : Basis σ K W) (w : W) (d : σ →₀ ℕ) :
    (aux_sym_378 e w).coeff d = ∑ j, e.repr w j * if Finsupp.single j 1 = d then 1 else 0 := by
  simp only [aux_sym_378, Basis.constr_apply_fintype, Basis.equivFun_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]

theorem coeff_finsupp_eq_lem_8 (e : Basis σ K W) (w : W) (i : σ) :
    (aux_sym_378 e w).coeff (Finsupp.single i 1) = e.repr w i := by
  rw [coeff_finsupp_eq_lem_6]
  simp [Finsupp.single_left_inj one_ne_zero]

theorem finsupp_eq_lem_91 (o : aux_sym_1238 σ) (e : Basis σ K W) (w : W) (i : σ)
    (h0 : ∀ j, aux_sym_8865 o i j → e.repr w j = 0) (hu : e.repr w i ≠ 0) :
    o.degree (aux_sym_378 e w) = Finsupp.single i 1 := by
  apply o.toSyn.injective
  apply le_antisymm
  · rw [o.degree_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_finsupp_eq_lem_6] at hd
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    by_cases hdj : Finsupp.single j 1 = d
    · subst hdj
      rcases eq_or_ne j i with rfl | hji
      · exact le_rfl
      · rcases aux_sym_8865.aux_sym_134 o hji with h | h
        · exact le_of_lt h
        · exact absurd (by rw [h0 j h, zero_mul]) hj
    · exact absurd (by simp [hdj]) hj
  · apply o.le_degree
    rw [MvPolynomial.mem_support_iff, coeff_finsupp_eq_lem_8]
    exact hu

end h_step_27652

theorem aux_lem_4601 : auxDef_4923 := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC V hV m D φ hφ α hα
  have := hx.closed
  obtain ⟨w, hw, hgen⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  have hu : ∀ i, e.repr (w i) i ≠ 0 := fun i h =>
    aux_ne_zero_lem_924 (M i) V (by rw [← (hw i).2.2, h, map_zero])
  have aux_sym_8921 : ∀ i, o.degree (aux_sym_378 e (w i)) = Finsupp.single i 1 := fun i =>
    finsupp_eq_lem_91 o e (w i) i (hw i).2.1 (hu i)
  have aux_sym_706 : ∀ i, aux_sym_378 e (w i) ≠ 0 := fun i h => by
    have := coeff_finsupp_eq_lem_8 e (w i) i
    rw [h] at this
    simp at this
    exact hu i this.symm
  set P : (σ →₀ ℕ) → MvPolynomial σ K := fun β => ∏ i, aux_sym_378 e (w i) ^ β i with hP
  have hPdeg : ∀ β, o.degree (P β) = β := by
    intro β
    rw [hP, o.degree_prod (fun i _ => pow_ne_zero _ (aux_sym_706 i))]
    simp_rw [o.degree_pow, aux_sym_8921]
    ext j
    simp
  have hPc : ∀ β, (P β).coeff β = ∏ i, e.repr (w i) i ^ β i := by
    intro β
    have h := o.leadingCoeff_prod_of_mem_nonZeroDivisors (s := Finset.univ)
      (P := fun i => aux_sym_378 e (w i) ^ β i) (fun i _ => by
        rw [o.leadingCoeff_pow]
        refine mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ?_)
        rw [MonomialOrder.leadingCoeff, aux_sym_8921, coeff_finsupp_eq_lem_8]
        exact hu i)
    have h' : o.leadingCoeff (P β) = (P β).coeff β := by
      rw [MonomialOrder.leadingCoeff, hPdeg]
    rw [← h', hP]
    simp only at h ⊢
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [o.leadingCoeff_pow, MonomialOrder.leadingCoeff, aux_sym_8921, coeff_finsupp_eq_lem_8]
  have h1 : ∀ β d, (P β).coeff d ≠ 0 → o.toSyn d ≤ o.toSyn β := fun β d h => by
    have := o.le_degree (MvPolynomial.mem_support_iff.mpr h)
    rwa [hPdeg] at this
  have h2 : ∀ β, (P β).coeff β ≠ 0 := fun β => by
    rw [hPc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu i)
  have hR : ∀ g ∈ (G : Set W), aux_sym_378 e g ∈ aux_sym_208 V 1 (Set.range fun i => aux_sym_378 e (w i)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := hgen g (aux_mem_lem_122 hg)
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact aux_mem_lem_1466 ⟨i, rfl⟩ ((V.valuation_le_one_iff _).mpr (hc i))
  have h_step_18103 : ∀ β i, P β * aux_sym_378 e (w i) = P (β + Finsupp.single i 1) := by
    intro β i
    simp only [hP, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    simp
  have hT : ∀ n, ∀ p ∈ (aux_sym_378 e '' (G : Set W)) ^ n, p ∈ aux_sym_208 V 1 (Set.range P) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [pow_zero, Set.mem_one] at hp
      subst hp
      exact aux_mem_lem_122 ⟨0, by simp [hP]⟩
    | succ n ih =>
      intro p hp
      rw [pow_succ] at hp
      obtain ⟨a, ha, b, hb, rfl⟩ := hp
      obtain ⟨g, hg, rfl⟩ := hb
      refine aux_le_lem_8642 (by rw [mul_one]) ?_ (aux_mem_lem_17 (ih a ha) (hR g hg))
      rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, (h_step_18103 β i).symm⟩
  have hφ' : φ ∈ aux_sym_208 V (aux_decl_53 D V * 1) (Set.range P) := aux_le_lem_9776 (hT m) hφ
  obtain ⟨c, hc, rfl⟩ := sum_le_of_mvpoly_lem_2 hφ'
  rw [coeff_sum_eq_of_mvpoly_lem_60 o h1 h2 c α hα, map_mul, hPc, map_prod, aux_lem_32305, aux_lem_21235]
  simp_rw [map_pow, (hw _).2.2]
  rw [mul_comm (∏ i, _)]
  exact mul_le_mul' (by simpa using hc α) le_rfl

end aux_sym_5167.AuxNs6225.AuxNs4727
