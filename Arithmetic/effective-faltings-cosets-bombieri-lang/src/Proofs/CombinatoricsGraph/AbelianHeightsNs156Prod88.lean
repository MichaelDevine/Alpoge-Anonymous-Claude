module

public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
import Proofs.CombinatoricsGraph.CorollariesCardNatDeg

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Polynomial Arithmetic2.V.EffectiveForm

private noncomputable def prodDef_88 (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem combinatorics_graph_eq_lem_2898 (J : ℕ) :
    (prodDef_88 J).map (Int.castRingHom ℚ) = prodDef_96 J := by
  simp [prodDef_88, prodDef_96, Polynomial.map_prod]

private theorem card_coeff_nat_deg_le_lem_4 (J : ℕ) : (prodDef_88 J).natDegree = J := by
  rw [prodDef_88, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem coeff_abs_le_lem_28 {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem coeff_abs_le_lem_18 (J k : ℕ) :
    |(prodDef_88 J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [prodDef_88, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [prodDef_88, Finset.prod_range_succ, ← prodDef_88, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := coeff_abs_le_lem_28 (by positivity) ih k
    calc |(prodDef_88 J * X).coeff k - (J : ℤ) * (prodDef_88 J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem combinatorics_graph_prop_lem_1562 {g J : ℕ} (matrix_eq_zero_lem_168 : J ≤ g) :
    AbelianHeightsFieldNs8 (max g ((g + 1) ^ g)) (prodDef_88 J) := by
  refine ⟨(card_coeff_nat_deg_le_lem_4 J).le.trans (matrix_eq_zero_lem_168.trans (le_max_left _ _)), fun k => ?_⟩
  refine (coeff_abs_le_lem_18 J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) matrix_eq_zero_lem_168)
  exact_mod_cast this.trans (le_max_right _ _)

theorem combinatorics_graph_eq_lem_3264 : IsLinearRecurrenceEqPred124 := by
  intro G G' hL hS g d J hd matrix_eq_zero_lem_168 F _ _ hF x hx
  have h_step_hyp_55074 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (h_step_hyp_55074.core_arithmetic_le_lem_262 1 g) (le_trans ?_ (h_step_hyp_55074.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (h_step_hyp_55074.abelian_heights_le_lem_2 hg₁) (by norm_num)
  have mvpoly_poly_coeff_eq_lem_106 := combinatorics_graph_eq_lem_2898 J
  have h := hS _ d (prodDef_88 J) (hd.trans (le_max_left _ _)) (combinatorics_graph_prop_lem_1562 matrix_eq_zero_lem_168)
    (mvpoly_poly_coeff_eq_lem_106 ▸ (card_nat_deg_eq_lem J).1) F hF x (by rwa [mvpoly_poly_coeff_eq_lem_106])
  rw [mvpoly_poly_coeff_eq_lem_106] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := log_height_le_lem_88 x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end Corollaries.AbelianHeightsNs156
