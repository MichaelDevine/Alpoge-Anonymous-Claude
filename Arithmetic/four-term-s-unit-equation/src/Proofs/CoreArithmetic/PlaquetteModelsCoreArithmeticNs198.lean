module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2342
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic152
import Proofs.CoreArithmetic.PlaquetteModelsPrimeExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def CoreArithmeticNs198 (e x C C' : ℕ) : Prop := ∀ (V : Val) (MatrixLinearNs718 : Frame) (T h i₀ i₁ v₀ K n : ℕ), IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    CoreArithmeticNs2008 MatrixLinearNs718 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open CoreArithmeticNs796 in
theorem core_arithmetic_exists_lem_36 {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : IsCoreArithmeticLePred120 x c c₂ C) (H' : MatrixLinearReductionNs x C C') : ∃ C'', CoreArithmeticNs198 e x C C'' := by
  have artinGaloisDef_132 : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have h_le_hyp_548 : 60 ≤ combinatoricsGraphDef_290 C := Nat.le_add_left _ _
  obtain ⟨r, μ, abelianHeightsDef_526, μ2, hX, hA⟩ := mvpoly_poly_exists_lem_32 (32 * (2 * combinatoricsGraphDef_290 C + 1)) (4 * combinatoricsGraphDef_290 C + 2) (by omega) (by omega)
    (h1.trans artinGaloisDef_132) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * combinatoricsGraphDef_290 C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨prop_fld_1720, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (IsCoreArithmeticLePred500 C μ * 4 * c₂ ^ r + prop_fld_1720) := ⟨_, rfl⟩
  obtain ⟨D₁, h_step_hyp_53654⟩ : ∃ D₁, D₁ = 8 * IsCoreArithmeticLePred500 C μ * x ^ r * combinatoricsGraphDef_290 C := ⟨_, rfl⟩
  obtain ⟨δ, h_step_hyp_21206⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (prop_fld_1720 + (x ^ r * combinatoricsGraphDef_290 C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz h_eq_hyp_5310 val_fld_4140 hk₀ hv1 matrix_linear_eq_lem_4296 h_log_le_hyp_782 h_val_hyp_28 => ?_⟩
  have CoreArithmeticNs2858 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at val_fld_4140 hk₀
  have core_arithmetic_le_lem_1308 : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have matrix_linear_eq_lem_6526 : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans val_fld_4140
  have hβ := core_arithmetic_le_lem_5692 (x := x) (a := C' + 1) core_arithmetic_le_lem_1308 hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have abelianHeightsDef_260 : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have complexAnalyticDef_38 : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have complexAnalyticDef_128 : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : matrixLinearDef_900 (x ^ (l + 1) * w₀ * (x ^ r * (combinatoricsGraphDef_290 C * T))) ≤ (prop_fld_1720 + (x ^ r * combinatoricsGraphDef_290 C + 1) + 1) ^ 3 * l ^ 3 := by
    refine log_le_lem_776 (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact core_arithmetic_le_lem_362 (by omega) _
  have h_mem_hyp_2270 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_hyp_9606 : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have h_le_hyp_266 : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have h_step_hyp_45436 : IsCoreArithmeticLePred500 C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = IsCoreArithmeticLePred500 C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (IsCoreArithmeticLePred500 C μ * 4 * c₂ ^ r * l) * 2 ^ (prop_fld_1720 * l) := Nat.mul_le_mul (core_arithmetic_le_lem_362 (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos h_le_hyp_9606
  have h_le_hyp_13146 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := artinGaloisDef_40 H H' E (by omega) artinGaloisDef_132 h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) abelianHeightsDef_526 (by omega) hX (by omega) complexAnalyticDef_128 (le_trans (by gcongr; omega) abelianHeightsDef_260) (complexAnalyticDef_38.trans abelianHeightsDef_260) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) h_step_hyp_45436
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← h_step_hyp_53654] at Lv
  have h_eq_hyp_8910 := tensor_liouville_le_lem_110 (x ^ (l + 1) * w₀ * (x ^ r * (combinatoricsGraphDef_290 C * T)))
  generalize matrixLinearDef_900 (x ^ (l + 1) * w₀ * (x ^ r * (combinatoricsGraphDef_290 C * T))) = Λ at *
  obtain ⟨D, coreArithmeticDef_430⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← coreArithmeticDef_430] at Lv
  have D1 : 4000 * (combinatoricsGraphDef_290 C + 1) ≤ D :=
    calc 4000 * (combinatoricsGraphDef_290 C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * combinatoricsGraphDef_290 C) := by omega
      _ ≤ D := by
          rw [coreArithmeticDef_430, h_step_hyp_53654]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((prop_fld_1720 + (x ^ r * combinatoricsGraphDef_290 C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [coreArithmeticDef_430]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [h_step_hyp_21206]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (abelian_heights_le_lem_6 (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact matrix_linear_eq_lem_6526 _ matrix_linear_ne_zero_lem_334
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (abelian_heights_le_lem_6 (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact matrix_linear_eq_lem_6526 _ core_arithmetic_exists_lem_1208
  have hg := core_arithmetic_le_lem_3960 (μ := μ) h0 (eA ▸ hA) hz (by omega) (core_arithmetic_exists_lem_182.trans h_eq_hyp_5310)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have CoreArithmeticNs1616 : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have CoreArithmeticNs3740 : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ matrix_linear_eq_lem_4296)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have MatrixLinearNs1676 := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have PolynomialRingsNs1568 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have MatrixLinearNs2614 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) CoreArithmeticNs3740)
  rw [mul_add_one, mul_comm _ W'] at PolynomialRingsNs1568
  rw [← mul_assoc W'] at MatrixLinearNs1676 PolynomialRingsNs1568 MatrixLinearNs2614
  change convex_measure_eq_lem_7024 W' k ≤ v at MatrixLinearNs1676
  have MatrixLinearNs1368 : v ≤ 2 * convex_measure_eq_lem_7024 W' k := by rw [convex_measure_eq_lem_7024]; omega
  have y : A ^ (Nat.log μ k + 1) * D * convex_measure_eq_lem_7024 W' k ≤ z ^ 2 * lam * v := by gcongr
  have schemesCurvesDef_414 : K * (A ^ (Nat.log μ k + 1) * D * convex_measure_eq_lem_7024 W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := prime_exists_lem Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk CoreArithmeticNs3740 (by have := Nat.mul_le_mul_right v₀ polynomial_rings_eq_lem_2634; linarith) (y.trans h_val_hyp_28)
  exact CoreArithmeticNs2008.mono B ⟨hj, schemesCurvesDef_414, Nat.mul_le_mul_right _ schemesCurvesDef_414, le_rfl, y⟩ (core_arithmetic_prop_lem_3280 E.1 hi hi') CoreArithmeticNs1616 le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end PlacedTensorLiouville.PlaquetteModels
