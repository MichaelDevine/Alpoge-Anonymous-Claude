import Proofs.CoreArithmetic.WittSubspaceNs392CoreArithmeticLtPart4
import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSum

open scoped ENNReal
open Finset

namespace Arithmetic2.WittSubspaceNs392

theorem core_arithmetic_eq_lem_17506 {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using WittJetPolynomials.CoreArithmeticNs1034.polynomial_rings_eq_lem_104 hr one_pos

theorem core_arithmetic_eq_lem_15800 {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [core_arithmetic_eq_lem_17506 hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem core_arithmetic_eq_of_sum_lem_52 {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := WittJetPolynomials.CoreArithmeticNs1034.polynomial_rings_ne_lem_4 hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h_abs_hyp_36 : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal log_height_finrank_eq_zero_of_mvpoly_poly_lem]
  simp_rw [h_abs_hyp_36]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, core_arithmetic_eq_lem_17506 hr,
    ← ENNReal.ofReal_toReal log_height_finrank_eq_zero_of_mvpoly_poly_lem, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem prod_eq_of_sum_lem_62 {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [sum_prod_eq_lem_76 n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = j
    · subst core_arithmetic_eq_lem_15176
      simp [core_arithmetic_eq_of_sum_lem_52 (hr v)]
    · simp [core_arithmetic_eq_lem_15176, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem exp_le_lem_326 {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem sum_le_lem_670 {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def IsDiscrEqZeroPred (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  artin_galois_eq_lem_56 p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def IsCoreArithmeticLePred484 (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((IsDiscrEqZeroPred p m T j).toReal / (1 - (IsDiscrEqZeroPred p m T j).toReal))

private theorem core_arithmetic_lt_lem_496 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    IsDiscrEqZeroPred p m T j < 1 :=
  pow_lt_one₀ zero_le (core_arithmetic_lt_lem_280 hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem prod_eq_lem_398 (p m : ℕ) (T : ℝ) :
    matrix_linear_eq_lem_60 p m T = ∏ j, (1 - IsDiscrEqZeroPred p m T j)⁻¹ :=
  sum_prod_eq_lem_78 _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem prod_prop_of_sum_lem_16 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (IsAbsPropPred p α : ℝ≥0∞) * artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (IsDiscrEqZeroPred p m T j * (1 - IsDiscrEqZeroPred p m T j)⁻¹) *
        ∏ v, (1 - IsDiscrEqZeroPred p m T v)⁻¹ := by
  have h_step_hyp_44462 : ∀ α : Fin m → ℕ, artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p α = ∏ j, IsDiscrEqZeroPred p m T j ^ α j := by
    intro α
    simp only [MatrixLinearNs108, IsDiscrEqZeroPred, ← pow_mul, prod_pow_eq_pow_sum]
  have h_step_hyp_19300 : ∀ α : Fin m → ℕ, (IsAbsPropPred p α : ℝ≥0∞) * artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, IsDiscrEqZeroPred p m T v ^ α v) := by
    intro α
    rw [h_step_hyp_44462, IsAbsPropPred, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h_step_hyp_19300]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, prod_eq_of_sum_lem_62 _ (core_arithmetic_lt_lem_496 hp hT) j]
  ring

private theorem core_arithmetic_le_lem_5438 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ IsCoreArithmeticLePred484 p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (WittJetPolynomials.CoreArithmeticNs1034.polynomial_rings_ne_lem_4 (core_arithmetic_lt_lem_496 hp hT j)).le))

private theorem exp_eq_lem_52 (p m : ℕ) (T : ℝ) (j : Fin m) :
    (IsDiscrEqZeroPred p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [IsDiscrEqZeroPred, artin_galois_eq_lem_56, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem core_arithmetic_le_lem_3426 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ IsCoreArithmeticLePred484 p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (exp_le_lem_326 hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [IsCoreArithmeticLePred484, exp_eq_lem_52]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem sum_le_lem_140 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, IsCoreArithmeticLePred484 p m T j := by
  have h_le_hyp_2206 := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => core_arithmetic_le_lem_3426 hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have h_eq_hyp_2824 : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have h_eq_hyp_9550 := sum_le_lem_670 (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, h_eq_hyp_2824] at h_le_hyp_2206
  linarith

theorem core_arithmetic_lt_lem_820 : IsSumExistsPred142 := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, IsCoreArithmeticLePred484 p m T j, sum_nonneg fun j _ => core_arithmetic_le_lem_5438 hp hT j,
    sum_le_lem_140 hp hT, ?_⟩
  · rw [prod_eq_lem_398]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [prod_eq_lem_398]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (core_arithmetic_lt_lem_496 hp hT j)).ne'
  · rw [prod_prop_of_sum_lem_16 hp hT, prod_eq_lem_398,
      ENNReal.ofReal_sum_of_nonneg fun j _ => core_arithmetic_le_lem_5438 hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [IsCoreArithmeticLePred484, ENNReal.ofReal_mul (by positivity),
      core_arithmetic_eq_lem_15800 (core_arithmetic_lt_lem_496 hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end Arithmetic2.WittSubspaceNs392
