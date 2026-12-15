module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1234

theorem convex_measure_prop_of_matrix_sum_lem {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_step_hyp_61424 : 0 < X := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have matrix_linear_eq_lem_9940 : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have core_arithmetic_eq_lem_23628 : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem zmod_eq_lem_1006 {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem artin_galois_le_lem_2856 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨-c, by simp [coreArithmeticDef_198], by simp⟩
  · exact ⟨0, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩

theorem artin_galois_eq_lem_3860 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem artin_galois_eq_zero_lem_274 (c : ℤ) : coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [coreArithmeticDef_198]

theorem log_card_le_lem_90 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem artin_galois_eq_zero_lem_54 {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    IsMatrixMatrixEqPred14 f (coreArithmeticDef_198 ((c : ℤ) : 𝓞 L)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((c : K)) : OnePoint K)) = 0 := by
  simp [IsMatrixMatrixEqPred14, coreArithmeticDef_198, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]


theorem core_arithmetic_le_lem_104 {k PolynomialRingsNs748 R B T artinGaloisDef_1328 cont_deriv_norm_eq_lem_4 h_mem_hyp_3274 Hn hu MatrixLinearNs1282 : ℝ} (hk : 3 ≤ k) (h_le_hyp_3060 : PolynomialRingsNs748 = 0 ∨ 1 ≤ PolynomialRingsNs748) (h_le_hyp_3438 : PolynomialRingsNs748 ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (prop_fld_2202 : artinGaloisDef_1328 ≤ T) (h_card_le_hyp_84 : 0 ≤ cont_deriv_norm_eq_lem_4) (h_mem_hyp_2236 : 1 ≤ h_mem_hyp_3274) (hcard : cont_deriv_norm_eq_lem_4 * h_mem_hyp_3274 ≤ T)
    (h_le_hyp_3378 : 1 ≤ Hn) (h_log_le_hyp_1018 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (h_mem_hyp_4102 : MatrixLinearNs1282 = (k + 2) * (R + B + T + 100)) :
    300 ≤ MatrixLinearNs1282 ∧ k * PolynomialRingsNs748 ≤ MatrixLinearNs1282 ∧ k * B ≤ MatrixLinearNs1282 ∧ B ≤ MatrixLinearNs1282 ∧ artinGaloisDef_1328 ≤ MatrixLinearNs1282 ∧ 2 * R + 1 ≤ MatrixLinearNs1282 ∧ cont_deriv_norm_eq_lem_4 ≤ MatrixLinearNs1282 ∧
      Real.log (2 * Hn * k * PolynomialRingsNs748) ≤ MatrixLinearNs1282 ∧ 0 ≤ Real.log (2 * Hn * k * PolynomialRingsNs748) ∧
      Real.log (2 * (Hn + hu) * (k * PolynomialRingsNs748 + 1)) ≤ MatrixLinearNs1282 ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * PolynomialRingsNs748 + 1)) := by
  have h_le_hyp_5574 : 0 ≤ PolynomialRingsNs748 := by rcases h_le_hyp_3060 with h | h <;> linarith
  have h_step_hyp_14068 : 0 ≤ R := h_le_hyp_5574.trans h_le_hyp_3438
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_le_hyp_14672 : 0 < k := by linarith
  have schemes_curves_mem_lem_272 : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have h_step_hyp_60374 : MatrixLinearNs1282 = k * A + 2 * A := by rw [h_mem_hyp_4102, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have h_step_hyp_62032 : k ≤ k * A := le_mul_of_one_le_right h_le_hyp_14672.le (by linarith)
  have h_le_hyp_334 : A ≤ k * A := le_mul_of_one_le_left (by linarith) schemes_curves_mem_lem_272
  have h_le_hyp_1224 : k * PolynomialRingsNs748 ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_14672.le
  have h_zmod_hyp_30 : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_14672.le
  have hTS : T ≤ MatrixLinearNs1282 := by linarith
  have h_card_le_hyp_292 : cont_deriv_norm_eq_lem_4 ≤ T := by
    have := le_mul_of_one_le_right h_card_le_hyp_84 h_mem_hyp_2236
    linarith
  have h_norm_lt_hyp_74 : 0 < Hn := by linarith
  have h_le_hyp_4670 : 0 ≤ k * PolynomialRingsNs748 := mul_nonneg h_le_hyp_14672.le h_le_hyp_5574
  have hX1 : 0 < k * PolynomialRingsNs748 + 1 := by linarith
  have h_log_height_le_hyp_16 : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases h_le_hyp_3060 with h0 | h_le_hyp_9978
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos h_norm_lt_hyp_74) h_le_hyp_14672).ne' (by linarith : (0 : ℝ) < PolynomialRingsNs748).ne',
        Real.log_mul (mul_pos two_pos h_norm_lt_hyp_74).ne' h_le_hyp_14672.ne', Real.log_mul two_ne_zero h_norm_lt_hyp_74.ne']
      have abs_exists_lem_148 := Real.log_le_sub_one_of_pos h_le_hyp_14672
      have primeDef_224 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < PolynomialRingsNs748 by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases h_le_hyp_3060 with h0 | h_le_hyp_9978
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 schemes_curves_mem_lem_272) h_le_hyp_9978)
  · have hpos : 0 < 2 * (Hn + hu) * (k * PolynomialRingsNs748 + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * PolynomialRingsNs748 + 1) ≤ 4 * Hn * (k * PolynomialRingsNs748 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) h_norm_lt_hyp_74).ne' hX1.ne', Real.log_mul (by norm_num) h_norm_lt_hyp_74.ne']
    have core_arithmetic_le_lem_2090 : Real.log 4 ≤ 2 := by
      have matrix_linear_eq_lem_662 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have primeDef_224 := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem mvpoly_poly_eq_lem_30 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.matrix_linear_exists_lem_470 P n a ∧ ((s : ℤ) : PrimeZmodPrimeStruct P) = w.ι P hP a := by
  refine ⟨(((w.prime_zmod_mem_fld P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.prime_mem_fld P hP n a, w.matrix_eq_lem_658 hP]
  · rw [w.prime_mem_fld_2 P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.prime_zmod_mem_fld P hP (m + 1) a).val : ℕ) : PrimeZmodPrimeStruct P) =
        (((w.prime_zmod_mem_fld P hP 1 a).val : ℕ) : PrimeZmodPrimeStruct P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.prime_mem_fld P hP (m + 1) a]
        exact (zmod_eq_lem_1006 (P : ℕ) (by omega) _).symm
    exact key n

theorem log_le_lem_1424 {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem log_le_of_abs_lem {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [core_arithmetic_eq_lem_15176]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact diff_on_diff_exists_lem_8 v

theorem polynomial_rings_le_lem_1534 {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (h_step_hyp_61424 : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX h_step_hyp_61424 (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) h_step_hyp_61424)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end ArtinGaloisNs1234

end AnalyticZeroFree.Field.Quantitative
