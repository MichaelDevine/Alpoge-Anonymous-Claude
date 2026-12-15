module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleSumsCardEq62
import Proofs.MatrixLinear.PlacedTensorLiouvilleFieldMatrix46
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphSumsNs
open MatrixLinearNs110 ConvexMeasureNs2026

theorem log_le_lem_942 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    coreArithmeticDef_2634 n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) matrix_linear_mem_of_mvpoly_poly_lem_134 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (mono_abs_le_lem_30 hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem log_height_le_lem_88 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem matrix_linear_le_lem_1738 {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    IsLogPrimeEqPred ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        IsLogPrimeEqPred (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        IsLogPrimeEqPred (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + IsLogPrimeEqPred (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have matrix_linear_le_lem_536 : ∀ n ≤ 4 * (R + 1) ^ 2, coreArithmeticDef_2634 n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast log_le_lem_942 hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := matrix_linear_le_lem_536 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := matrix_linear_le_lem_536 _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := matrix_linear_le_lem_536 _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := matrix_linear_le_lem_536 _ (sq (j + 1 + 1) (by omega))
  have matrix_linear_le_lem_1336 : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (log_height_le_lem_88 p)
  simp only [IsLogPrimeEqPred, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k)

abbrev PolynomialRingsNs6 (P : Nat.Primes) : Type := {E' : Data2 (A.res P).M k // E.ArtinGaloisNs1788 P E'}

def ArtinGaloisStruct12 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

theorem core_arithmetic_exists_lem_208 {C : ℝ} (hC : d.IsLogPrimeSumExistsPred4 C) {e : ℕ} (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) (hR : 1 ≤ E.PolynomialRingsNs1248) :
    ∃ ε, CombinatoricsGraphSumsNs2 d (E.polynomialRingsDef_1168 e) (fun P (E' : PolynomialRingsNs6 E P) => E'.1.polynomialRingsDef_1168 e) ε (2 * ArtinGaloisStruct12 d E C) := by
  obtain ⟨deg, δ, nonneg, sum, sum_ne_zero_of_abs_lem⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, witt_subspace_le_lem_1076 E.toData2 E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [ArtinGaloisStruct12]
    linarith [sum s]
  · rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs826.convex_measure_eq_lem_1834 (core_arithmetic_le_of_prime_lem_86 E P E'.1 E'.2 e), A.convex_measure_eq_lem_6836]
    linarith [sum_ne_zero_of_abs_lem P E'.1 E'.2, nonneg P]

theorem prime_ne_zero_of_coprime_lem (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem convex_measure_eq_lem_2842 {P : Nat.Primes} (E' : PolynomialRingsNs6 E P) : E'.1.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [Data2.PolynomialRingsNs1248, E'.2.2.2, Data2.PolynomialRingsNs1248]

def artinGaloisDef_40 (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.PolynomialRingsNs1248 + 1) * (2 * ArtinGaloisStruct12 d E C) +
  (104 * (E.PolynomialRingsNs1248 + 1) ^ 2 * Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) + 2 * (E.PolynomialRingsNs1248 + 1) * ht p)

theorem core_arithmetic_exists_of_coprime_lem_10 {C : ℝ} (hC : d.IsLogPrimeSumExistsPred4 C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.PolynomialRingsNs1248) :
    ∃ ε, CombinatoricsGraphSumsNs2 d ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))
      (fun P (E' : PolynomialRingsNs6 E P) => (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (E.PolynomialRingsNs1248 - j)) ε (artinGaloisDef_40 d E C p) := by
  have hR : 1 ≤ E.PolynomialRingsNs1248 := by omega
  have hH := CoreArithmeticFieldNs48.convex_measure_eq_zero_lem_708 E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.PolynomialRingsNs1248) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := core_arithmetic_exists_lem_208 d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.card_eq_lem_300 _).IsAbsExistsPred156 _ le_rfl (matrix_coeff_lt_lem_2 (j + 1) (j + 1 + 2 * E.PolynomialRingsNs1248))).tensorLiouvilleDef_10 _ size
    (matrix_linear_prop_lem_542 E (j + 1) _)
  have schemes_curves_prop_lem_482 := middle.IsAbsExistsPred156 _ height (matrix_linear_prop_lem_2266 p j)
  rw [primeDef, matrix_linear_eq_lem_11964 E.toData2 E.cast (prime_ne_zero_of_coprime_lem ℚ hp) hj]
  refine ⟨_, (schemes_curves_prop_lem_482.congr fun P E' => ?_).mono ?_⟩
  · have step := matrix_linear_eq_lem_11964 E'.1 E'.2.1 (prime_ne_zero_of_coprime_lem _ hp) (j := j) (by rwa [convex_measure_eq_lem_2842])
    rwa [E'.2.2.2, convex_measure_eq_lem_2842] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.PolynomialRingsNs1248 - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.PolynomialRingsNs1248 + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [artinGaloisDef_40, count]
  linarith [matrix_linear_le_lem_1738 hj hH p]

end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
