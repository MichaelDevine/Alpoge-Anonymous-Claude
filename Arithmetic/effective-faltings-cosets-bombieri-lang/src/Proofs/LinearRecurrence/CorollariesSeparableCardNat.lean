module
public import Proofs.CoreArithmetic.CorollariesProd106

@[expose] public section

namespace Corollaries

open Polynomial

theorem separable_card_nat_deg_mem_lem (s : Finset ℕ) : (∏ t ∈ s, (X + C (t : ℤ))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_add_C _,
    Finset.sum_congr rfl fun (t : ℕ) _ => natDegree_X_add_C (t : ℤ)]
  simp

theorem separable_prod_mem_lem_6 (s : Finset ℕ) :
    ((∏ t ∈ s, (X + C (t : ℤ))).map (Int.castRingHom ℚ)).Separable := by
  have h : (∏ t ∈ s, (X + C (t : ℤ))).map (Int.castRingHom ℚ) = ∏ t ∈ s, (X - C (-(t : ℚ))) := by
    simp [Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma nat_deg_eq_lem_212 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (coeffNatDegSumDef_18 f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [coeffNatDegSumDef_18, eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

theorem prod_mem_lem_266 (s : Finset ℕ) (a b : ℤ) :
    coeffNatDegSumDef_18 (∏ t ∈ s, (X + C (t : ℤ))) a b = ∏ t ∈ s, (a + t * b) := by
  have h_step_hyp_18768 : (∏ t ∈ s, (X + C (t : ℤ))).Monic := monic_prod_of_monic _ _ fun t _ => monic_X_add_C _
  rcases eq_or_ne b 0 with rfl | hb
  · rw [coeffNatDegSumDef_18, separable_card_nat_deg_mem_lem, Finset.sum_eq_single s.card]
    · have hc := h_step_hyp_18768.coeff_natDegree
      rw [separable_card_nat_deg_mem_lem] at hc
      rw [hc, Nat.sub_self, pow_zero, one_mul, mul_one]
      simp
    · intro i hi coeff_ne_zero_of_val_lem
      have hlt : i < s.card := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) coeff_ne_zero_of_val_lem
      simp [Nat.sub_ne_zero_of_lt hlt]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have h := nat_deg_eq_lem_212             (∏ t ∈ s, (X + C (t : ℤ))) a hb
    rw [separable_card_nat_deg_mem_lem] at               h
    have key : (coeffNatDegSumDef_18 (∏ t ∈ s, (X + C (t : ℤ))) a b : ℚ) = ((∏ t ∈ s, (a + t * b) : ℤ) : ℚ) := by
      rw [h, Polynomial.map_prod, eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      push_cast
      refine Finset.prod_congr rfl fun t _ => ?_
      simp
      field_simp
    exact_mod_cast key

end Corollaries
