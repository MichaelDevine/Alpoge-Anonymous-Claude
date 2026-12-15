module
public import Proofs.ArtinGalois.LocTensorLiouvilleUltra

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial

variable {L Γ₀ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

theorem coeff_prod_le_lem_4 {ι : Type} (s : Finset ι) (y : ι → L) (hy : ∀ i, v (y i) ≤ 1)
    (k : ℕ) : v ((∏ i ∈ s, (X - C (y i))).coeff k) ≤ 1 := by
  have key : (∏ i ∈ s, (X - C (y i))) =
      (∏ i ∈ s, (X - C (⟨y i, (v.mem_integer_iff _).2 (hy i)⟩ : v.integer))).map v.integer.subtype := by
    rw [Polynomial.map_prod]
    simp
  rw [key, Polynomial.coeff_map]
  exact (v.mem_integer_iff _).1 (SetLike.coe_mem _)

theorem coeff_prod_eq_lem_4 {ι : Type} (s : Finset ι) (y : ι → L) (γ : L ≃ₐ[ℚ] L) (k : ℕ) :
    γ ((∏ i ∈ s, (X - C (y i))).coeff k) = (∏ i ∈ s, (X - C (γ (y i)))).coeff k := by
  have e : (∏ i ∈ s, (X - C (y i))).map (γ : L →+* L) = ∏ i ∈ s, (X - C (γ (y i))) := by
    rw [Polynomial.map_prod]
    simp
  rw [← e, Polynomial.coeff_map]
  rfl

theorem val_lt_of_prime_spectrum_ideal_norm_lem {P : L[X]} {θ : L} (hP : ∀ k, v (P.coeff k) < 1) (hθ : v θ ≤ 1) :
    v (P.eval θ) < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hθ i)) (hP i)

theorem coeff_prod_exists_lem_4 {ι : Type} (s : Finset ι) (y : ι → L) (θ : L) (γ : L ≃ₐ[ℚ] L)
    (hy : ∀ i, v (y i) ≤ 1) (h_step_hyp_37332 : ∀ i, v (γ (y i)) ≤ 1) (hθ : v θ ≤ 1) (witt_subspace_eq_zero_lem_174 : ∃ i ∈ s, y i = θ)
    (hunit : ∀ i ∈ s, v (γ (y i) - θ) = 1) :
    ∃ k, v (γ ((∏ i ∈ s, (X - C (y i))).coeff k) - (∏ i ∈ s, (X - C (y i))).coeff k) = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have hlt : ∀ k, v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).coeff k) < 1 := by
    intro k
    rw [Polynomial.coeff_sub, ← coeff_prod_eq_lem_4]
    refine lt_of_le_of_ne ((v.map_sub _ _).trans (max_le ?_ ?_)) (coeff_ne_zero_of_val_lem k)
    · rw [coeff_prod_eq_lem_4]
      exact coeff_prod_le_lem_4 v s _ h_step_hyp_37332 k
    · exact coeff_prod_le_lem_4 v s y hy k
  have h1 := val_lt_of_prime_spectrum_ideal_norm_lem v hlt hθ
  have h2 : v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).eval θ) = 1 := by
    obtain ⟨i₀, hi₀, hy₀⟩ := witt_subspace_eq_zero_lem_174
    have hz : ∏ i ∈ s, (X - C (y i)).eval θ = 0 := Finset.prod_eq_zero hi₀ (by simp [hy₀])
    rw [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod, hz, sub_zero, map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show θ - γ (y i) = -(γ (y i) - θ) by ring, Valuation.map_neg]
    exact hunit i hi
  exact (ne_of_lt h1) h2

end Arithmetic2.WittSubspaceWeightNs10.Loc

open Polynomial Arithmetic2.WittSubspaceWeightNs10.Loc in
theorem Arithmetic2.WittSubspaceWeightNs10.Loc.val_eq_lem_412 : Arithmetic2.WittSubspaceWeightNs10.Loc.PolyCoeffValStruct := by
  unfold Arithmetic2.WittSubspaceWeightNs10.Loc.PolyCoeffValStruct
  intro L _ _ w S H θ h_eq_hyp_1224 hint matrix_linear_mem_of_ideal_lem_42 γ hγ
  refine coeff_prod_exists_lem_4 (w.valuation L) _ (fun h : H => (h : L ≃ₐ[ℚ] L) θ) θ γ
    (fun h => hint h) (fun h => ?_) ?_ ?_ (fun h _ => ?_)
  · simpa [AlgEquiv.mul_apply] using hint (γ * h)
  · simpa using hint 1
  · exact ⟨1, by simp, by simp⟩
  · have hS : γ * (h : L ≃ₐ[ℚ] L) ∉ S := fun hm => hγ ((Subgroup.mul_mem_cancel_right H h.2).1 (h_eq_hyp_1224 hm))
    simpa [AlgEquiv.mul_apply] using matrix_linear_mem_of_ideal_lem_42 _ hS
