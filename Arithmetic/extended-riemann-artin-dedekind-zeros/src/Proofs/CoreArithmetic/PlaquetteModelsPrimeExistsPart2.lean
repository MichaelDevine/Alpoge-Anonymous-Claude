module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureEqPart2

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

lemma prime_exists_lem {b μ e A E D k₀ W₀ v₁ : ℕ} (H : CoreArithmeticNs172 V MatrixLinearNs718 T h i₀ i₁ K b μ e A E D k₀ W₀ v₁)
    (hF : MatrixLinearNs718.Flat i₀ i₁ h) (K1 : 1 ≤ K) (core_arithmetic_ne_zero_lem_264 : 0 < μ) (coreArithmeticDef_222 : e ≤ E) (A2 : 2 ≤ A)
    (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ convex_measure_eq_lem_7024 W k → A ^ j * D * convex_measure_eq_lem_7024 W k ≤ 2 ^ T →
    CoreArithmeticNs2008 MatrixLinearNs718 T h i ⟨j * E, K * (A ^ j * D * convex_measure_eq_lem_7024 W k), K * (A ^ j * D * convex_measure_eq_lem_7024 W k) * (k₀ + 1) ^ 2, 0,
      A ^ j * D * convex_measure_eq_lem_7024 W k⟩ W (2 ^ (2 * k)) (b * k) := by
  induction j <;> intro i W k hi hj hk hT hW core_arithmetic_eq_lem_15176 hY <;> rcases le_or_gt k k₀ with core_arithmetic_exists_lem_758 | core_arithmetic_exists_lem_758
  any_goals
    guard_hyp core_arithmetic_exists_lem_758 : k ≤ k₀
    refine CoreArithmeticNs2008.mono (CoreArithmeticNs2008.polynomialRingsDef_20 (W := W) (N := 2 ^ (2 * k)) (b := b * k) (k := 2 * k) le_rfl)
      ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (core_arithmetic_prop_lem_3280 hF hi hj)
      le_rfl le_rfl le_rfl
    dsimp only
    calc _ ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr <;> [nlinarith; omega]
      _ = 1 * (1 * (4000 * (b + 1)) * convex_measure_eq_lem_7024 W k) * (k₀ + 1) ^ 2 := by unfold convex_measure_eq_lem_7024; ring
      _ ≤ _ := by gcongr <;> first | assumption | exact Nat.one_le_pow _ _ (by omega)
  · simp at hk; omega
  rename_i j ih
  rw [add_one_mul] at hj
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = A ^ (j + 1) * D * convex_measure_eq_lem_7024 W k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = D * convex_measure_eq_lem_7024 W k := ⟨_, rfl⟩
  have h_eq_hyp_3140 : 2 * z ≤ Y := by
    rw [hz, hY', pow_succ, mul_assoc]
    exact Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le (Nat.one_le_pow _ _ (by omega)) A2)
  obtain ⟨W', hW', hv', hA', hs⟩ := H i W k hi core_arithmetic_exists_lem_758 hT hW core_arithmetic_eq_lem_15176 (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = A ^ j * D * convex_measure_eq_lem_7024 W' (k / μ) := ⟨_, rfl⟩
  have h_step_hyp_55360 : 2 * y ≤ Y := by
    rw [hy, hY', pow_succ]; linarith [Nat.mul_le_mul_left (A ^ j * D) hA']
  have B := ih (i + e) W' (k / μ) (by omega) (by omega)
    ((Nat.div_lt_iff_lt_mul core_arithmetic_ne_zero_lem_264).2 (by rwa [← pow_succ])) ((Nat.div_le_self _ _).trans hT)
    (hW.trans hW') (core_arithmetic_eq_lem_15176.trans hv') (by omega)
  rw [← hy] at B
  have hyz : y + z ≤ Y := by omega
  rw [← hY']
  refine CoreArithmeticNs2008.mono (hs _ (by show i + (j * E + E) ≤ i₁; omega) B) ⟨?_, ?_, ?_, le_rfl, ?_⟩
    (core_arithmetic_prop_lem_3280 hF hi (by rw [add_one_mul]; omega)) le_rfl le_rfl le_rfl <;>
    simp only [core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_le_lem_5968, matrixLinearDef_962, add_one_mul, ← hz] <;>
    linarith [Nat.mul_le_mul_left K hyz,
      Nat.mul_le_mul_right ((k₀ + 1) ^ 2) (Nat.mul_le_mul_left K hyz),
      Nat.le_mul_of_pos_right (K * z) (by positivity : 0 < (k₀ + 1) ^ 2)]

lemma mvpoly_poly_exists_lem_32 {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (core_arithmetic_le_lem_5742 : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = a ^ e * d := ⟨_, rfl⟩
  have matrixLinearDef_510 : d ≤ m := hm ▸ Nat.le_mul_of_pos_left d (pow_pos a0 e)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = x ^ (2 * m) / d := ⟨_, rfl⟩
  have log_sum_prod_exists_lem : 2 * m ≤ μ := by
    rw [hμ, Nat.le_div_iff_mul_le d0]
    have h2 : 2 * m ≤ 2 ^ m := by
      have := Nat.lt_pow_self (n := m - 1) (by norm_num : 1 < 2)
      have e2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    calc 2 * m * d ≤ 2 * m * (2 * m) := by gcongr; omega
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2 h2
      _ = 2 ^ (2 * m) := by ring
      _ ≤ x ^ (2 * m) := Nat.pow_le_pow_left core_arithmetic_le_lem_5742 _
  refine ⟨2 * m, μ, by omega, by omega, hμ ▸ Nat.mul_div_le _ _, ?_⟩
  calc (a * c ^ (2 * m)) ^ e = a ^ e * (c ^ e) ^ (2 * m) := by
        rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ (2 * m) := by gcongr
    _ ≤ a ^ e * (d * (μ + 1)) := by gcongr; rw [hμ]; exact (Nat.lt_mul_div_succ _ d0).le
    _ ≤ a ^ e * (d * (2 * μ)) := by gcongr; omega
    _ = 2 * m * μ := by rw [hm]; ring
    _ ≤ μ ^ 2 := by rw [sq]; gcongr

lemma core_arithmetic_le_lem_3960 {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (matrix_linear_mem_lem_1776 : 1 ≤ z)
    (hz : A ≤ z) : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  have hL : A ^ Nat.log μ k ≤ z := by
    rcases Nat.eq_zero_or_pos k with rfl | linear_recurrence_eq_lem_476
    · simpa using matrix_linear_mem_lem_1776
    rw [← Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm _ _ _
      _ ≤ (μ ^ 2) ^ Nat.log μ k := Nat.pow_le_pow_left hA _
      _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm _ _ _
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self μ (by omega)) _
      _ ≤ z ^ e := hk
  rw [pow_succ, sq]; exact Nat.mul_le_mul hL hz

lemma core_arithmetic_le_lem_362 {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right a l1))

lemma core_arithmetic_le_lem_5692 {x a n T l : ℕ} (core_arithmetic_le_lem_1308 : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) := by
  have hx : x ^ (l + 1) ≤ (2 ^ x) ^ (2 * l) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num : 1 < 2)).le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h7 : 7 ≤ 2 ^ l :=
    (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) core_arithmetic_le_lem_1308)
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5))
      ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr
        · omega
        · exact core_arithmetic_le_lem_362 (by omega) a
    _ = 2 ^ ((2 * x + a + 11) * l) := by ring

lemma log_le_lem_776 {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : matrixLinearDef_900 y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 : Nat.log 2 y ≤ g * l := (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) _).le
  unfold matrixLinearDef_900
  calc (Nat.log 2 y + 1) ^ 3 ≤ ((g + 1) * l) ^ 3 :=
        Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3
    _ = (g + 1) ^ 3 * l ^ 3 := mul_pow _ _ _

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels
