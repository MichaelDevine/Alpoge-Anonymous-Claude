import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section h_step_hyp_31346

variable {K : Type} [Field K] {σ : Type}

theorem val_le_of_mvpoly_poly_lem_8 {V : ValuationSubring K} {γ : V.ValueGroup}
    {P : (σ →₀ ℕ) → MvPolynomial σ K} {φ : MvPolynomial σ K} (h : φ ∈ convex_measure_mem_lem_12 V γ (Set.range P)) :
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

theorem coeff_eq_of_mvpoly_poly_lem_304 (o : artinGaloisDef_192 σ) {P : (σ →₀ ℕ) → MvPolynomial σ K}
    (h1 : ∀ β d, (P β).coeff d ≠ 0 → o.toSyn d ≤ o.toSyn β) (h2 : ∀ β, (P β).coeff β ≠ 0)
    (c : (σ →₀ ℕ) →₀ K) (α : σ →₀ ℕ)
    (hα : ∀ β, α ≺[o] β → (c.sum fun β a => a • P β).coeff β = 0) :
    (c.sum fun β a => a • P β).coeff α = c α * (P α).coeff α := by
  have hcoeff : ∀ d, (c.sum fun β a => a • P β).coeff d =
      ∑ β ∈ c.support, c β * (P β).coeff d := by
    intro d
    simp [Finsupp.sum]
  have hle : ∀ β ∈ c.support, o.toSyn β ≤ o.toSyn α := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨β₀, hβ₀, hlt⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨β₁, hβ₁, hmax⟩ := c.support.exists_max_image o.toSyn ⟨β₀, hβ₀⟩
    have hz := hα β₁ (lt_of_lt_of_le hlt (hmax β₀ hβ₀))
    rw [hcoeff, Finset.sum_eq_single β₁] at hz
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hβ₁) (h2 β₁) hz
    · intro β hβ coeff_ne_zero_of_val_lem
      have h0 : (P β).coeff β₁ = 0 := by
        by_contra h
        exact coeff_ne_zero_of_val_lem (o.toSyn.injective (le_antisymm (hmax β hβ) (h1 β β₁ h)))
      rw [h0, mul_zero]
    · intro h
      exact absurd hβ₁ h
  rw [hcoeff, Finset.sum_eq_single α]
  · intro β hβ coeff_ne_zero_of_val_lem
    have h0 : (P β).coeff α = 0 := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (o.toSyn.injective (le_antisymm (hle β hβ) (h1 β α h)))
    rw [h0, mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype σ]

theorem coeff_sum_eq_lem_20 (e : Basis σ K W) (w : W) (d : σ →₀ ℕ) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 e w).coeff d = ∑ j, e.repr w j * if Finsupp.single j 1 = d then 1 else 0 := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Basis.constr_apply_fintype, Basis.equivFun_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]

theorem coeff_eq_lem_462 (e : Basis σ K W) (w : W) (i : σ) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 e w).coeff (Finsupp.single i 1) = e.repr w i := by
  rw [coeff_sum_eq_lem_20]
  simp [Finsupp.single_left_inj one_ne_zero]

theorem deg_eq_lem_56 (o : artinGaloisDef_192 σ) (e : Basis σ K W) (w : W) (i : σ)
    (h0 : ∀ j, ArtinGaloisNormNs2 o i j → e.repr w j = 0) (hu : e.repr w i ≠ 0) :
    o.degree (matrix_linear_prop_of_mvpoly_poly_lem_16 e w) = Finsupp.single i 1 := by
  apply o.toSyn.injective
  apply le_antisymm
  · rw [o.degree_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_sum_eq_lem_20] at hd
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    by_cases hdj : Finsupp.single j 1 = d
    · subst hdj
      rcases eq_or_ne j i with rfl | hji
      · exact le_rfl
      · rcases ArtinGaloisNormNs2.matrix_linear_eq_lem_60 o hji with h | h
        · exact le_of_lt h
        · exact absurd (by rw [h0 j h, zero_mul]) hj
    · exact absurd (by simp [hdj]) hj
  · apply o.le_degree
    rw [MvPolynomial.mem_support_iff, coeff_eq_lem_462]
    exact hu

end h_step_hyp_31346

theorem artin_galois_eq_lem_1384 : IsArtinGaloisEqPred798 := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC V hV m D φ hφ α hα
  have := hx.closed
  obtain ⟨w, hw, hgen⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  have hu : ∀ i, e.repr (w i) i ≠ 0 := fun i h =>
    artin_galois_ne_zero_lem_692 (M i) V (by rw [← (hw i).2.2, h, map_zero])
  have IsPolyCoeffNatDegLePred6 : ∀ i, o.degree (matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i)) = Finsupp.single i 1 := fun i =>
    deg_eq_lem_56 o e (w i) i (hw i).2.1 (hu i)
  have core_arithmetic_eq_zero_lem_46 : ∀ i, matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i) ≠ 0 := fun i h => by
    have := coeff_eq_lem_462 e (w i) i
    rw [h] at this
    simp at this
    exact hu i this.symm
  set P : (σ →₀ ℕ) → MvPolynomial σ K := fun β => ∏ i, matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i) ^ β i with hP
  have hPdeg : ∀ β, o.degree (P β) = β := by
    intro β
    rw [hP, o.degree_prod (fun i _ => pow_ne_zero _ (core_arithmetic_eq_zero_lem_46 i))]
    simp_rw [o.degree_pow, IsPolyCoeffNatDegLePred6]
    ext j
    simp
  have hPc : ∀ β, (P β).coeff β = ∏ i, e.repr (w i) i ^ β i := by
    intro β
    have h := o.leadingCoeff_prod_of_mem_nonZeroDivisors (s := Finset.univ)
      (P := fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i) ^ β i) (fun i _ => by
        rw [o.leadingCoeff_pow]
        refine mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ?_)
        rw [MonomialOrder.leadingCoeff, IsPolyCoeffNatDegLePred6, coeff_eq_lem_462]
        exact hu i)
    have h' : o.leadingCoeff (P β) = (P β).coeff β := by
      rw [MonomialOrder.leadingCoeff, hPdeg]
    rw [← h', hP]
    simp only at h ⊢
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [o.leadingCoeff_pow, MonomialOrder.leadingCoeff, IsPolyCoeffNatDegLePred6, coeff_eq_lem_462]
  have h1 : ∀ β d, (P β).coeff d ≠ 0 → o.toSyn d ≤ o.toSyn β := fun β d h => by
    have := o.le_degree (MvPolynomial.mem_support_iff.mpr h)
    rwa [hPdeg] at this
  have h2 : ∀ β, (P β).coeff β ≠ 0 := fun β => by
    rw [hPc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu i)
  have hR : ∀ g ∈ (G : Set W), matrix_linear_prop_of_mvpoly_poly_lem_16 e g ∈ convex_measure_mem_lem_12 V 1 (Set.range fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := hgen g (artin_galois_mem_lem_82 hg)
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact artin_galois_mem_of_val_lem_26 ⟨i, rfl⟩ ((V.valuation_le_one_iff _).mpr (hc i))
  have h_step_hyp_20462 : ∀ β i, P β * matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i) = P (β + Finsupp.single i 1) := by
    intro β i
    simp only [hP, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    simp
  have hT : ∀ n, ∀ p ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 e '' (G : Set W)) ^ n, p ∈ convex_measure_mem_lem_12 V 1 (Set.range P) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [pow_zero, Set.mem_one] at hp
      subst hp
      exact artin_galois_mem_lem_82 ⟨0, by simp [hP]⟩
    | succ n ih =>
      intro p hp
      rw [pow_succ] at hp
      obtain ⟨a, ha, b, hb, rfl⟩ := hp
      obtain ⟨g, hg, rfl⟩ := hb
      refine val_le_lem_248 (by rw [mul_one]) ?_ (complex_analytic_mem_lem_2 (ih a ha) (hR g hg))
      rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, (h_step_hyp_20462 β i).symm⟩
  have hφ' : φ ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 D V * 1) (Set.range P) := artin_galois_le_lem_3436 (hT m) hφ
  obtain ⟨c, hc, rfl⟩ := val_le_of_mvpoly_poly_lem_8 hφ'
  rw [coeff_eq_of_mvpoly_poly_lem_304 o h1 h2 c α hα, map_mul, hPc, map_prod, core_arithmetic_le_lem_6606, convex_measure_eventually_lem_94]
  simp_rw [map_pow, (hw _).2.2]
  rw [mul_comm (∏ i, _)]
  exact mul_le_mul' (by simpa using hc α) le_rfl

end Arithmetic2.Parshin.MatrixLinearNs1896
