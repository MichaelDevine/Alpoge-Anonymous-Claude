module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly9

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem eq_of_poly_finset_lem {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (h_step_51926 : F₁.natDegree = 2 * n₁ + 1) (h_step_20940 : E₁.Monic)
    (h_step_9878 : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (h_step_44829 : F₂.natDegree = 2 * n₂ + 1)
    (h_step_26162 : E₂.Monic) (h_step_55587 : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (aux_sym_1515 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (h_step_26162.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (h_step_20940.pow e)
  have h_step_28935 : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (h_step_26162.pow e), natDegree_pow, natDegree_pow, h_step_51926, h_step_55587]
    ring
  have h_step_17269 : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (h_step_20940.pow e), natDegree_pow, natDegree_pow, h_step_44829, h_step_9878]
    ring
  have aux_sym_8526 : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using aux_sym_1515 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (h_step_28935 ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (h_step_17269 ▸ hS))
  refine ⟨?_, aux_sym_8526⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, aux_sym_8526]
  rw [coeff_C_mul, coeff_C_mul, ← h_step_28935, hP.coeff_natDegree, h_step_28935, ← h_step_17269, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end AuxNs3019.AuxNs273
