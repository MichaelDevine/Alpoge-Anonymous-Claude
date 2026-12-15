module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CoreArithmeticNs796

variable {V : Val} {MatrixLinearNs718 : Frame} {T h i₀ i₁ K : ℕ}

lemma prime_exists_lem {b μ e A E D k₀ W₀ v₁ : ℕ} (H : CoreArithmeticNs172 V MatrixLinearNs718 T h i₀ i₁ K b μ e A E D k₀ W₀ v₁) (hF : MatrixLinearNs718.Flat i₀ i₁ h)
    (K1 : 1 ≤ K) (core_arithmetic_ne_zero_lem_264 : 0 < μ) (coreArithmeticDef_222 : e ≤ E) (A2 : 2 ≤ A) (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ convex_measure_eq_lem_7024 W k → A ^ j * D * convex_measure_eq_lem_7024 W k ≤ 2 ^ T →
    CoreArithmeticNs2008 MatrixLinearNs718 T h i ⟨j * E, K * (A ^ j * D * convex_measure_eq_lem_7024 W k), K * (A ^ j * D * convex_measure_eq_lem_7024 W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * convex_measure_eq_lem_7024 W k⟩
      W (2 ^ (2 * k)) (b * k) := by
  have plain : ∀ j i W k, i₀ ≤ i → i + j * E ≤ i₁ → k ≤ k₀ →
      CoreArithmeticNs2008 MatrixLinearNs718 T h i ⟨j * E, K * (A ^ j * D * convex_measure_eq_lem_7024 W k), K * (A ^ j * D * convex_measure_eq_lem_7024 W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * convex_measure_eq_lem_7024 W k⟩
        W (2 ^ (2 * k)) (b * k) := fun j i W k hi hi' hk => by
    refine CoreArithmeticNs2008.mono (CoreArithmeticNs2008.polynomialRingsDef_20 le_rfl) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (core_arithmetic_prop_lem_3280 hF hi hi')
      le_rfl le_rfl le_rfl
    calc W * (1000 * 2 ^ (2 * k) * (b * k + 1) * (2 * k + 1) ^ 2)
        ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr
          · linarith [b.zero_le, k.zero_le]
          · omega
      _ = 1 * (1 * (4000 * (b + 1)) * convex_measure_eq_lem_7024 W k) * (k₀ + 1) ^ 2 := by rw [convex_measure_eq_lem_7024]; ring
      _ ≤ K * (A ^ j * D * convex_measure_eq_lem_7024 W k) * (k₀ + 1) ^ 2 := by gcongr; exact Nat.one_le_pow _ _ (by omega)
  induction j with
  | zero => exact fun i W k hi hi' hk _ _ _ _ => plain 0 i W k hi hi' (by simp at hk; omega)
  | succ j ih =>
    intro i W k hi hi' hk hT hW core_arithmetic_eq_lem_15176 hvol
    rcases le_or_gt k k₀ with hk₀ | hk₀
    · exact plain _ i W k hi hi' hk₀
    have A1 : 1 ≤ A ^ j := Nat.one_le_pow _ _ (by omega)
    have a1 : 2 * (D * convex_measure_eq_lem_7024 W k) ≤ A ^ (j + 1) * D * convex_measure_eq_lem_7024 W k :=
      calc 2 * (D * convex_measure_eq_lem_7024 W k) = 1 * 2 * D * convex_measure_eq_lem_7024 W k := by ring
        _ ≤ A ^ j * A * D * convex_measure_eq_lem_7024 W k := by gcongr
    obtain ⟨W', abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, B⟩ := H i W k hi hk₀ hT hW core_arithmetic_eq_lem_15176 (by omega)
    have a2 : 2 * (A ^ j * D * convex_measure_eq_lem_7024 W' (k / μ)) ≤ A ^ (j + 1) * D * convex_measure_eq_lem_7024 W k :=
      calc 2 * (A ^ j * D * convex_measure_eq_lem_7024 W' (k / μ)) = A ^ j * D * (2 * convex_measure_eq_lem_7024 W' (k / μ)) := by ring
        _ ≤ A ^ j * D * (A * convex_measure_eq_lem_7024 W k) := by gcongr
        _ = _ := by ring
    rw [add_one_mul] at hi'
    have B' := B _ (by simpa only [add_assoc] using hi') (ih (i + e) W' (k / μ) (by omega) (by omega)
      ((Nat.div_lt_iff_lt_mul core_arithmetic_ne_zero_lem_264).2 hk) ((Nat.div_le_self _ _).trans hT) (hW.trans abelianHeightsDef_260) (core_arithmetic_eq_lem_15176.trans complexAnalyticDef_38) (by omega))
    refine CoreArithmeticNs2008.mono B' ?_ (core_arithmetic_prop_lem_3280 hF hi (by simpa only [add_one_mul] using hi')) le_rfl le_rfl le_rfl
    generalize A ^ (j + 1) * D * convex_measure_eq_lem_7024 W k = y, A ^ j * D * convex_measure_eq_lem_7024 W' (k / μ) = y', D * convex_measure_eq_lem_7024 W k = y'' at *
    have a3 : y' + y'' ≤ y := by omega
    have polynomial_rings_le_lem_1128 := Nat.mul_le_mul_left K a3
    have polynomial_rings_le_lem_1056 := Nat.mul_le_mul_right ((k₀ + 1) ^ 2) polynomial_rings_le_lem_1128
    have polynomial_rings_exists_lem_148 : K * y'' ≤ K * y'' * (k₀ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, matrixLinearDef_962, add_one_mul]
    rw [mul_add] at polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
    rw [add_mul] at polynomial_rings_le_lem_1056
    omega

lemma mvpoly_poly_exists_lem_32 {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (core_arithmetic_le_lem_5742 : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  have a1 : 1 ≤ a ^ e := Nat.one_le_pow _ _ a0
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * a ^ e * d * d := ⟨_, rfl⟩
  have h1 : r ≤ x ^ r := (Nat.lt_pow_self core_arithmetic_le_lem_5742).le
  have h2 : 2 * a ^ e * d ≤ x ^ r / d := (Nat.le_div_iff_mul_le d0).2 (hr ▸ h1)
  have h3 := Nat.lt_mul_div_succ (x ^ r) d0
  have h4 : 2 ≤ x ^ r / d := le_trans (by nlinarith) h2
  refine ⟨r, x ^ r / d, by rw [hr]; positivity, h4, Nat.mul_div_le _ _, ?_⟩
  generalize x ^ r / d = μ at *
  calc (a * c ^ r) ^ e = a ^ e * (c ^ e) ^ r := by rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ r := by gcongr
    _ ≤ a ^ e * (d * (2 * μ)) := Nat.mul_le_mul_left _ (h3.le.trans (by gcongr; omega))
    _ = 2 * a ^ e * d * μ := by ring
    _ ≤ μ * μ := by gcongr
    _ = μ ^ 2 := (sq μ).symm

lemma core_arithmetic_le_lem_3960 {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (matrix_linear_mem_lem_1776 : 1 ≤ z) (hz : A ≤ z) :
    A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  rw [pow_succ, sq]
  refine Nat.mul_le_mul ?_ hz
  rcases k.eq_zero_or_pos with rfl | linear_recurrence_eq_lem_476
  · simpa using matrix_linear_mem_lem_1776
  refine (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).1 (le_trans ?_ hk)
  calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm ..
    _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
    _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm ..
    _ ≤ k ^ 2 := by gcongr; exact Nat.pow_log_le_self μ linear_recurrence_eq_lem_476.ne'

lemma abelian_heights_le_lem_6 {l : ℕ} (sqrtNormIntegralDef : 2 ≤ l) (a : ℕ) : a ≤ l ^ a := (Nat.lt_pow_self sqrtNormIntegralDef).le

lemma core_arithmetic_le_lem_362 {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (abelian_heights_le_lem_6 le_rfl a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ l1))

lemma core_arithmetic_le_lem_5692 {x a n T l : ℕ} (core_arithmetic_le_lem_1308 : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) :=
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr ?_ * (?_ * (?_ * (?_ * ?_) ^ 5))
        · exact (Nat.pow_le_pow_left (abelian_heights_le_lem_6 le_rfl x) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
        · exact hn.trans hT
        · exact core_arithmetic_le_lem_362 (by omega) a
        · exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos core_arithmetic_le_lem_1308)
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring

lemma log_le_lem_776 {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : matrixLinearDef_900 y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 := (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow one_lt_two _)
  rw [matrixLinearDef_900, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels
