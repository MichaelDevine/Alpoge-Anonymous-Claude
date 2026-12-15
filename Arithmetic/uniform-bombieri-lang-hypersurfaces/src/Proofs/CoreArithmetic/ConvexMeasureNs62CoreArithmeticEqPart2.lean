module
public import Proofs.AbelianHeights.ConvexMeasureNs62Sum532

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem core_arithmetic_eq_of_card_nat_deg_lem {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (h_nat_deg_hyp_78 : F₁.natDegree = 2 * n₁ + 1) (h_step_hyp_23638 : E₁.Monic)
    (h_nat_deg_hyp_8 : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (h_nat_deg_hyp_64 : F₂.natDegree = 2 * n₂ + 1)
    (h_step_hyp_29610 : E₂.Monic) (h_nat_deg_hyp_86 : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (zmodDef_48 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (h_step_hyp_29610.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (h_step_hyp_23638.pow e)
  have h_eq_hyp_4996 : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (h_step_hyp_29610.pow e), natDegree_pow, natDegree_pow, h_nat_deg_hyp_78, h_nat_deg_hyp_86]
    ring
  have h_step_hyp_19510 : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (h_step_hyp_23638.pow e), natDegree_pow, natDegree_pow, h_nat_deg_hyp_64, h_nat_deg_hyp_8]
    ring
  have coreArithmeticDef_2274 : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using zmodDef_48 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (h_eq_hyp_4996 ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (h_step_hyp_19510 ▸ hS))
  refine ⟨?_, coreArithmeticDef_2274⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, coreArithmeticDef_2274]
  rw [coeff_C_mul, coeff_C_mul, ← h_eq_hyp_4996, hP.coeff_natDegree, h_eq_hyp_4996, ← h_step_hyp_19510, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end Corollaries.ConvexMeasureNs62
