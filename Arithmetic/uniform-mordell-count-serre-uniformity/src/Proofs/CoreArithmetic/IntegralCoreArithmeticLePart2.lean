module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
import Proofs.CombinatoricsGraph.IntegralNcardNatDeg
import Proofs.WittSubspace.IntegralWittSubspaceEq
import Proofs.AbelianHeights.IntegralLogHeightLogPart2
import Proofs.CoreArithmetic.IntegralCoreArithmeticLe
import Proofs.CoreArithmetic.IntegralAbsLe1156

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

theorem core_arithmetic_le_lem_4620 : IsWittSubspaceEqPred924 := by
  intro G G' hGG' deriv_sum_eq_lem_42 fib n hn r φ H m T hφ hH hm hT hcard
  have h_le_hyp_1782 : 1 ≤ H := by
    obtain ⟨j, hj⟩ : ∃ j, φ.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      have : φ = 0 := Polynomial.ext fun j => by simp [h j]
      exact not_squarefree_zero (R := ℚ[X]) (by simpa [this] using hφ.1)
    have := hH j
    have : (1 : ℤ) ≤ |φ.coeff j| := Int.one_le_abs hj
    omega
  obtain ⟨hb1, hb2, h_mem_hyp_4052⟩ := core_arithmetic_le_lem_2388 hGG'.1 hn r
  have hG' := hGG'.2 (n + r)
  set good := {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ mvpolyPolyDef_66 (n - 1) (n • φ - X * derivative φ) p.1 p.2 ≠ 0}
    with h_step_hyp_58940
  have h_ncard_lt_hyp : (G (2 * n + r + 6) : ℕ∞) < (Prod.fst '' good).encard :=
    deriv_ncard_ne_zero_of_coprime_lem hn hφ hT (lt_of_le_of_lt (by exact_mod_cast hb1.trans hG') hcard)
  obtain ⟨q, ⟨p, ⟨hpT, hx, hy, h_step_hyp_26326⟩, rfl⟩, h_step_hyp_47216⟩ := fib (2 * n + r + 6) (Fin (n + 1) ⊕ Fin 2) Unit (Fin 3)
    (mvpolyPolySumDef_72 n) (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun i => ⟨(deriv_ne_zero_lem_40 n i).1.trans (by omega),
      (deriv_ne_zero_lem_40 n i).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩) ℚ trivial
    (coeffDef_28 n φ m) ((fun p : ℤ × ℤ => (matrixLinearDef_1406 p.1 p.2, mvpolyPolyDerivDef_42 n φ p.1 p.2)) '' good)
    (by
      rintro _ ⟨p, ⟨hpT, -, -, hΦ⟩, rfl⟩
      exact matrix_linear_prop_of_deriv_lem (by omega) (hT p hpT).1 hΦ)
    (by
      intro P hP IsPolyCoeffNatDegLePred6
      obtain ⟨_, ⟨a, ⟨p, hp, rfl⟩, rfl⟩, coeff_ne_zero_of_val_lem⟩ := mvpoly_poly_exists_lem_176
        (S := (Int.cast : ℤ → ℚ) '' (Prod.fst '' good)) (by rwa [Int.cast_injective.encard_image]) hP IsPolyCoeffNatDegLePred6
      exact ⟨_, ⟨p, hp, rfl⟩, coeff_ne_zero_of_val_lem⟩)
  dsimp only at h_step_hyp_47216
  obtain ⟨R, h_step_hyp_14068, h_step_hyp_35234, h_step_hyp_43862⟩ := deriv_sum_eq_lem_42 n hn φ H hφ hH
  set A : ℕ := G n with hA
  have hA1 : 1 ≤ A := (Nat.one_le_pow _ _ (by omega)).trans (hGG'.1.2 n)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := witt_subspace_prop_of_deriv_abs_lem (by omega) hm hx hy (hT p hpT).1 h_step_hyp_26326 h_step_hyp_14068
    ((h_step_hyp_43862 p.1 p.2).1 (hT p hpT).2) (B := (A : ℝ) * (H : ℝ) ^ A)
    (by exact_mod_cast (h_step_hyp_43862 p.1 p.2).2) h_step_hyp_47216
  have h_le_hyp_3772 := log_height_log_le_of_coeff_lem (n := n) (x := p.1) (by omega) h_le_hyp_1782 hH hm hy
  rw [Module.finrank_self, Rat.numberField_discr, show 2 * n + r + 6 + 1 = 2 * n + r + 7 by omega] at polynomial_rings_le_of_mvpoly_poly_lem_152
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at polynomial_rings_le_of_mvpoly_poly_lem_152
  set M : ℝ := max |(p.1 : ℝ)| |(p.2 : ℝ)| with hM
  have hM1 : 1 ≤ M := le_max_of_le_right (by exact_mod_cast Int.one_le_abs hy)
  set L := Real.log M with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg hM1
  have h_ne_zero_hyp_280 : (0 : ℝ) < H := by exact_mod_cast h_le_hyp_1782
  have h_ne_zero_hyp_1368 : (0 : ℝ) < A := by exact_mod_cast hA1
  have h_log_le_hyp_1030 : Real.log ((A : ℝ) * (H : ℝ) ^ A) = Real.log A + A * Real.log H := by
    rw [Real.log_mul h_ne_zero_hyp_1368.ne' (pow_ne_zero _ h_ne_zero_hyp_280.ne'), Real.log_pow]
  have h_step_hyp_37910 : Real.log |(R : ℝ)| ≤ Real.log A + A * Real.log H := by
    rw [← h_log_le_hyp_1030]
    exact Real.log_le_log (by exact_mod_cast abs_pos.2 h_step_hyp_14068) (by exact_mod_cast h_step_hyp_35234)
  have h_log_hyp_180 : Real.log (2 * M) = Real.log 2 + L := Real.log_mul two_ne_zero (by positivity)
  set K : ℝ := (G (2 * n + r + 7) : ℝ) with hK
  set k : ℝ := 2 * n + r + 7 with hk
  have h_lt_hyp_660 : 0 < k := by positivity
  have hk' : ((2 * n + r + 6 : ℕ) : ℝ) + 1 = k := by push_cast; ring
  rw [hk'] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hn2 : (1 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : (r : ℝ) * L ≤ (2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K) + Real.log |(m : ℝ)| +
      (2 * k * A + n + 1) * Real.log H := by
    have h1 : ((n : ℝ) - 2) * L - 2 * (Real.log A + A * Real.log H) ≤ 1 / k * (((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L)) + K := by
      have e := mul_le_mul_of_nonneg_left h_le_hyp_3772 (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [h_log_hyp_180] at e
      linarith
    have h2 : k * (((n : ℝ) - 2) * L) - 2 * k * (Real.log A + A * Real.log H) ≤ ((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L) + k * K := by
      have e := mul_le_mul_of_nonneg_left h1 h_lt_hyp_660.le
      have e' : k * (1 / k * (((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L)) + K) = ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L) + k * K := by
        field_simp
      rw [e'] at e
      linarith
    have h3 : (r : ℝ) * L + 4 * L ≤ k * (((n : ℝ) - 2) * L) := by
      have e : (r : ℝ) + 4 ≤ k * ((n : ℝ) - 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e h_le_hyp_4022]
    nlinarith
  have ha : (1 : ℤ) ≤ max |p.1| |p.2| := le_max_of_le_right (Int.one_le_abs hy)
  refine ⟨p, hpT, abs_le_of_log_exp_lem ha hm h_le_hyp_1782 (γ := 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K)
    (β := 2 * k * A + n + 1) ?_ ?_ ?_⟩
  · have e : 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K = ((2 * (2 * n + r + 7) : ℕ) : ℝ) *
        Real.log A + Real.log n + ((4 : ℕ) : ℝ) * Real.log 2 + (((2 * n + r + 7) * G (2 * n + r + 7) : ℕ) : ℝ) * 1 := by
      rw [hk, hK]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h_ne_zero_hyp_1368, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), Real.exp_log two_pos]
    have matrix_linear_eq_lem_9940 : Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ (3 : ℝ) ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have matrix_linear_eq_lem_662 : ((A ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) : ℕ) : ℝ) ≤
        G' (n + r) := by exact_mod_cast hb2.trans hG'
    have matrix_linear_eq_lem_8308 : (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤
        (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (by positivity)
    push_cast at matrix_linear_eq_lem_662
    norm_num at matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 ⊢
    linarith
  · have e : ((2 * (2 * n + r + 7) * A + n + 1 : ℕ) : ℝ) ≤ G' (n + r) := by exact_mod_cast h_mem_hyp_4052.trans hG'
    rw [hk]
    push_cast at e
    linarith
  · have e : Real.log ((max |p.1| |p.2| : ℤ) : ℝ) = L := by
      rw [hL, hM]
      push_cast
      rfl
    rw [e]
    linarith

end Corollaries.Integral
