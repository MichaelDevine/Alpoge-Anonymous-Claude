module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 Real

private theorem combinatorics_graph_prop_of_abs_lem_38 {A B : ℤ} {X : ℝ} (h_step_hyp_26672 : IsPrimeDvdPred4 A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : wittSubspaceDef_222 A B ≠ 0)
    (hN : (IsProdLePred24 A B : ℝ) ≤ X) (h_step_hyp_36490 : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    IsConvexMeasureNeZeroPred6 X (X ^ 2) A B := by
  refine ⟨h_step_hyp_26672, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ h_step_hyp_36490.le
    _ ≤ artin_galois_eq_lem_3504 A B := by exact_mod_cast le_max_left _ _

theorem combinatorics_graph_lt_lem_336 : IsCoreArithmeticEqPred2204 := by
  intro h_step_hyp_20848 C hC n X hX S hS
  have h_step_hyp_61424 : 0 < X := zero_lt_one.trans_le hX
  have h_ne_zero_hyp_1368 : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have h_step_hyp_54604 := h_step_hyp_20848 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have h_le_hyp_10804 := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact combinatorics_graph_prop_of_abs_lem_38 (hS q hq).1 (h_ne_zero_hyp_1368 q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have deriv_coeff_nat_deg_le_lem_6 : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h_step_hyp_57872 : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul h_step_hyp_61424.le, ← rpow_add h_step_hyp_61424]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (convexMeasureDef_114 n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add h_step_hyp_54604 (h_step_hyp_57872 ▸ h_le_hyp_10804)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end Corollaries.ConductorCount
