module
public import Proofs.IntermediateField.IntermediateFieldPolyTrace

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (k) in
def auxDef_7009 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : aux_sym_360 k F → F :=
  aux_sym_7233 t (-(γ * (t ^ (i + 1))⁻¹ * aux_sym_1376 k x t * (aux_sym_1376 k x t ^ n)⁻¹))

theorem aux_mem_lem_995 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : auxDef_7009 k x n t γ i ∈ aux_sym_4330 k F := by
  exact aux_mem_lem_1777 t _

theorem coeff_eq_of_poly_trace_lem_3 {x t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * aux_sym_1376 k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    sumDef_32 k x (h • auxDef_7009 k x n t γ i) = Q.coeff i := by
  have hD : aux_sym_1376 k x t ≠ 0 := (aux_iff_lem_1412 hx).1 ht
  have aux_sym_6778 : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * aux_sym_1376 k x t * (aux_sym_1376 k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * aux_sym_1376 k x t := by
    rw [hh]
    field_simp
  rw [auxDef_7009, aux_eq_lem_10803, e, coeff_eq_of_poly_trace_lem_2 hx ht aux_sym_6778, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem coeff_eq_of_poly_trace_lem {x t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * aux_sym_1376 k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    sumDef_32 k x (h • auxDef_7009 k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : aux_sym_1376 k x t ≠ 0 := (aux_iff_lem_1412 hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have aux_sym_6778 : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have h_step_39252 : aux_sym_1376 k x t ^ M * aux_sym_1376 k x t ^ p = aux_sym_1376 k x t ^ (p * n) * aux_sym_1376 k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * aux_sym_1376 k x t * (aux_sym_1376 k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * aux_sym_1376 k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (aux_sym_1376 k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have h_step_30864 : aux_sym_1376 k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * h_step_39252
  rw [auxDef_7009, aux_eq_lem_9346 _ _ hp, aux_eq_lem_10803, e, coeff_eq_of_poly_trace_lem_2 hx ht aux_sym_6778, coeff_neg, neg_neg]

theorem sum_eq_lem_317 {x : F} (hx : auxDef_12956 k x) {ι : Type} [Fintype ι]
    {α : ι → aux_sym_360 k F → F} (hα : ∀ l, α l ∈ aux_sym_4330 k F) (c : ι → k) (h : F) :
    sumDef_32 k x (h • ∑ l, c l • α l) = ∑ l, c l * sumDef_32 k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ aux_sym_4330 k F := fun l _ =>
    aux_mem_lem_316 ((aux_sym_4330 k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [sum_eq_of_finset_lem_46 hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => aux_eq_lem_2295 hx ((aux_sym_4330 k F).smul_mem h (hα l)) (c l)

theorem sum_eq_lem_440 {x : F} (hx : auxDef_12956 k x) {ι : Type} [Fintype ι]
    {α : ι → aux_sym_360 k F → F} (hα : ∀ l, α l ∈ aux_sym_4330 k F) (c : ι → k) (h : F) :
    sumDef_32 k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * sumDef_32 k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact sum_eq_lem_317 hx (fun l => aux_mem_lem_2732 (hα l) p) _ h

end aux_sym_5167.aux_sym_3096
