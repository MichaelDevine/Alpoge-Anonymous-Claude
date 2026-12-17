module
public import Proofs.Galois.GaloisNumberFieldPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial

variable {L Γ₀ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

theorem coeff_prod_le_of_finset_lem_3 {ι : Type} (s : Finset ι) (y : ι → L) (hy : ∀ i, v (y i) ≤ 1)
    (k : ℕ) : v ((∏ i ∈ s, (X - C (y i))).coeff k) ≤ 1 := by
  have key : (∏ i ∈ s, (X - C (y i))) =
      (∏ i ∈ s, (X - C (⟨y i, (v.mem_integer_iff _).2 (hy i)⟩ : v.integer))).map v.integer.subtype := by
    rw [Polynomial.map_prod]
    simp
  rw [key, Polynomial.coeff_map]
  exact (v.mem_integer_iff _).1 (SetLike.coe_mem _)

theorem coeff_prod_eq_lem_3 {ι : Type} (s : Finset ι) (y : ι → L) (γ : L ≃ₐ[ℚ] L) (k : ℕ) :
    γ ((∏ i ∈ s, (X - C (y i))).coeff k) = (∏ i ∈ s, (X - C (γ (y i)))).coeff k := by
  have e : (∏ i ∈ s, (X - C (y i))).map (γ : L →+* L) = ∏ i ∈ s, (X - C (γ (y i))) := by
    rw [Polynomial.map_prod]
    simp
  rw [← e, Polynomial.coeff_map]
  rfl

theorem eval_lt_of_poly_lem_2 {P : L[X]} {θ : L} (hP : ∀ k, v (P.coeff k) < 1) (hθ : v θ ≤ 1) :
    v (P.eval θ) < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hθ i)) (hP i)

theorem coeff_prod_eq_of_alg_hom_lem {ι : Type} (s : Finset ι) (y : ι → L) (θ : L) (γ : L ≃ₐ[ℚ] L)
    (hy : ∀ i, v (y i) ≤ 1) (h_step_32959 : ∀ i, v (γ (y i)) ≤ 1) (hθ : v θ ≤ 1) (aux_sym_6647 : ∃ i ∈ s, y i = θ)
    (hunit : ∀ i ∈ s, v (γ (y i) - θ) = 1) :
    ∃ k, v (γ ((∏ i ∈ s, (X - C (y i))).coeff k) - (∏ i ∈ s, (X - C (y i))).coeff k) = 1 := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have hlt : ∀ k, v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).coeff k) < 1 := by
    intro k
    rw [Polynomial.coeff_sub, ← coeff_prod_eq_lem_3]
    refine lt_of_le_of_ne ((v.map_sub _ _).trans (max_le ?_ ?_)) (aux_sym_8036 k)
    · rw [coeff_prod_eq_lem_3]
      exact coeff_prod_le_of_finset_lem_3 v s _ h_step_32959 k
    · exact coeff_prod_le_of_finset_lem_3 v s y hy k
  have h1 := eval_lt_of_poly_lem_2 v hlt hθ
  have h2 : v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).eval θ) = 1 := by
    obtain ⟨i₀, hi₀, hy₀⟩ := aux_sym_6647
    have hz : ∏ i ∈ s, (X - C (y i)).eval θ = 0 := Finset.prod_eq_zero hi₀ (by simp [hy₀])
    rw [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod, hz, sub_zero, map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show θ - γ (y i) = -(γ (y i) - θ) by ring, Valuation.map_neg]
    exact hunit i hi
  exact (ne_of_lt h1) h2

end aux_sym_5167.aux_sym_10678.Loc

open Polynomial aux_sym_5167.aux_sym_10678.Loc in
theorem aux_sym_5167.aux_sym_10678.Loc.aux_lem_30065 : aux_sym_5167.aux_sym_10678.Loc.numberFieldPolyAlgHomDef_6 := by
  unfold aux_sym_5167.aux_sym_10678.Loc.numberFieldPolyAlgHomDef_6
  intro L _ _ w S H θ h_step_7039 hint aux_sym_4717 γ hγ
  refine coeff_prod_eq_of_alg_hom_lem (w.valuation L) _ (fun h : H => (h : L ≃ₐ[ℚ] L) θ) θ γ
    (fun h => hint h) (fun h => ?_) ?_ ?_ (fun h _ => ?_)
  · simpa [AlgEquiv.mul_apply] using hint (γ * h)
  · simpa using hint 1
  · exact ⟨1, by simp, by simp⟩
  · have hS : γ * (h : L ≃ₐ[ℚ] L) ∉ S := fun hm => hγ ((Subgroup.mul_mem_cancel_right H h.2).1 (h_step_7039 hm))
    simpa [AlgEquiv.mul_apply] using aux_sym_4717 _ hS
