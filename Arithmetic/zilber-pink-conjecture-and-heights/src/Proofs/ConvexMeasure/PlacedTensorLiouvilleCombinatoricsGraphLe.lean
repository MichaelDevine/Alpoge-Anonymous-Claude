module
public import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSumPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

private theorem combinatorics_graph_le_lem_852 {R R₀ R₁ : ℕ} {C₁ C₂ C₃ C : ℝ} (h₀ : 1 ≤ R₀) (h₁ : 1 ≤ R₁) (c₁ : 0 ≤ C₁) (c₂ : 0 ≤ C₂)
    (c₃ : 0 ≤ C₃) (hC : 329 + 8 * C₁ + C₂ + 2 * C₃ ≤ C) (hR : R = 3 * R₀ + R₁) :
    Real.log 2 * (R₁ * R) + C₂ * R ^ 2 * Real.log (2 * R) + (Real.log 2 * (4 * R₁ * (R + R₀)) +
        coreArithmeticDef_2634 (2 * R + 2 * R₁) + 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) +
        3 * coreArithmeticDef_2634 ((2 * R₀ + 2) * (2 * R₁) + (2 * R + 2 * R₁))) +
      C₁ * ((2 * R : ℕ) : ℝ) ^ 2 * Real.log (2 * ((1 : ℕ) : ℝ) * ((2 * R : ℕ) : ℝ)) ≤
      C * R ^ 3 * Real.log (2 * R) := by
  have n : 1 ≤ R := by omega
  have m₁ := CoreArithmeticNs1568.log_le_lem_942 (m := 2 * R + 2 * R₁) n (by subst hR; nlinarith)
  have m₂ := CoreArithmeticNs1568.log_le_lem_942 (m := 4 * R₀ + 3) n (by subst hR; nlinarith)
  have m₃ := CoreArithmeticNs1568.log_le_lem_942 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * R + 2 * R₁)) n (by subst hR; nlinarith)
  have hR' : (R : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hR
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast h₀
  have r₁ : (1 : ℝ) ≤ R₁ := by exact_mod_cast h₁
  push_cast
  set r : ℝ := (R : ℝ)
  set L := Real.log (2 * r)
  have l₂ : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith)
  have l₀ : Real.log (2 * R₀) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have l₄ : Real.log (2 * 1 * (2 * r)) ≤ 2 * L := by
    rw [two_mul L, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have L₀ : 0 ≤ L := l₂.trans' (Real.log_nonneg one_le_two)
  have Q₀ : 0 ≤ r ^ 2 * L := by positivity
  have Q₁ : r ^ 2 * L ≤ r * (r ^ 2 * L) := le_mul_of_one_le_left Q₀ (by linarith)
  have t₁ := mul_le_mul l₂ (show (R₁ : ℝ) * r ≤ r ^ 2 by nlinarith) (by positivity) L₀
  have t₃ := mul_le_mul l₂ (show 4 * (R₁ : ℝ) * (r + R₀) ≤ 8 * r ^ 2 by nlinarith) (by positivity) L₀
  have h_le_hyp_3040 := mul_le_mul_of_nonneg_left l₄ (show 0 ≤ C₁ * (2 * r) ^ 2 by positivity)
  have tm : C₃ * (R₀ ^ 2 * Real.log (2 * R₀)) ≤ C₃ * (r ^ 2 * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) l₀ (Real.log_nonneg (by linarith)) (by positivity)) c₃
  have inner : C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * coreArithmeticDef_2634 (4 * R₀ + 3) ≤ (C₃ + 96) * (r ^ 2 * L) := by
    push_cast at m₂
    linarith
  have t₅ := (mul_le_mul_of_nonneg_left inner (show (0 : ℝ) ≤ 2 * R₁ by positivity)).trans
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) * R₁ ≤ 2 * r by linarith) (by positivity))
  have k₁ := mul_le_mul_of_nonneg_left Q₁ c₁
  have k₂ := mul_le_mul_of_nonneg_left Q₁ c₂
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := mul_le_mul_of_nonneg_right hC (show 0 ≤ r * (r ^ 2 * L) by positivity)
  push_cast at m₁ m₃
  nlinarith

theorem convex_measure_eventually_lem_28 : ∀ᶠ C in atTop, d.IsCoprimeLePred6 C := by
  obtain ⟨C₁, artinGaloisDef_1432, hC₁⟩ := (d.log_prime_sum_eventually_lem.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, combinatorics_graph_eq_lem_5482, hC₂⟩ := (d.witt_subspace_eventually_lem_26.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, h_lt_hyp_1176, tow⟩ := d.log_abs_le_lem_44
  filter_upwards [eventually_ge_atTop (329 + 8 * C₁ + C₂ + 2 * C₃)] with C hC
  intro a b c E R₀ R₁ ν a_pos hab add core_arithmetic_eq_of_prime_lem_4 prop_fld_1566 prop_fld_1070 fin range polynomial_rings_eq_lem_4394 off
  have h : CoreArithmeticNs1568.WittSubspaceNs66 a b c E R₀ R₁ ν := ⟨a_pos, hab, add, core_arithmetic_eq_of_prime_lem_4, prop_fld_1566, prop_fld_1070, fin, range, polynomial_rings_eq_lem_4394, off⟩
  have hac : a ≤ c := add ▸ Nat.le_add_right a b
  have ha : (0 : ℝ) < a := by exact_mod_cast a_pos
  have hc : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hx : (1 : ℚ) ≤ |(c / a : ℚ)| := by
    rw [abs_of_nonneg (by positivity), one_le_div (by exact_mod_cast a_pos)]
    exact_mod_cast hac
  have h_step_hyp_31662 := tow (E.z 0) R₀ (c / a) (fin 0) (by simpa using h.int 0) hx
  rw [show |((c / a : ℚ) : ℝ)| = c / a by push_cast; exact abs_of_pos (div_pos hc ha)] at h_step_hyp_31662
  have lo := h.IsPolynomialRingsLePred d h_step_hyp_31662
  have up := h.InjSurjStruct d combinatorics_graph_eq_lem_5482
  have G := artinGaloisDef_1432 h.primeCardDef ν (2 * E.PolynomialRingsNs1248) (by rw [h.core_arithmetic_le_lem_5328, h.PolynomialRingsNs1248]; omega)
  have H₁ : h.primeCardDef.H = 1 := rfl
  simp only [show ∀ v, h.primeCardDef.z v = E.z v.castSucc from fun _ => rfl, H₁, Fin.sum_univ_three,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at G
  have M := combinatorics_graph_le_lem_852 prop_fld_1566 prop_fld_1070 hC₁ hC₂ h_lt_hyp_1176 hC h.PolynomialRingsNs1248
  have lc := mul_nonneg (sq_nonneg (R₁ : ℝ)) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ c))
  linarith

end ConvexMeasureNs62
end PlacedTensorLiouville
