module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleSumsCardEq62Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldMatrix46
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphSumsNs
open MatrixLinearNs110 ConvexMeasureNs2026

theorem log_le_lem_942 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    coreArithmeticDef_2634 n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (mono_abs_le_lem_30 hn).trans ?_
  unfold coreArithmeticDef_2634
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem log_height_le_lem_88 (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem matrix_linear_le_lem_1738 {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    IsLogPrimeEqPred ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        IsLogPrimeEqPred (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        IsLogPrimeEqPred (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        IsLogPrimeEqPred (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => log_le_lem_942 hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have matrix_linear_eq_lem_9940 := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have matrix_linear_eq_lem_662 := key (j + 1 + 1) (by nlinarith)
  have h_eq_hyp_7622 := log_height_le_lem_88 p
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have val_fld_1682 : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc val_fld_1682 h_ne_zero_hyp_608 (by positivity)
  have matrix_linear_lt_lem_352 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) h_eq_hyp_7622
  simp only [IsLogPrimeEqPred, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at h_eq_hyp_7622 matrix_linear_lt_lem_352 ⊢
  push_cast at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 hc t2 matrix_linear_lt_lem_352 h_eq_hyp_7622 ⊢
  nlinarith
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k)

abbrev PolynomialRingsNs6 (P : Nat.Primes) : Type := {E' : Data2 (A.res P).M k // E.ArtinGaloisNs1788 P E'}

def ArtinGaloisStruct12 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

theorem core_arithmetic_exists_lem_208 {C : ℝ} (hC : d.IsLogPrimeSumExistsPred4 C) {e : ℕ} (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) (hR : 1 ≤ E.PolynomialRingsNs1248) :
    ∃ ε, CombinatoricsGraphSumsNs2 d (E.polynomialRingsDef_1168 e) (fun P (E' : PolynomialRingsNs6 E P) => E'.1.polynomialRingsDef_1168 e) ε (2 * ArtinGaloisStruct12 d E C) := by
  obtain ⟨IsPolyCoeffNatDegLePred6, δ, prop_fld_1244, h_mem_hyp_26, hδ⟩ := hC E e he hR
  refine ⟨δ, witt_subspace_le_lem_1076 E.toData2 E.fin e, prop_fld_1244, fun s => ?_, fun P E' => ?_⟩
  · have := h_mem_hyp_26 s
    rw [Finset.sum_neg_distrib] at IsPolyCoeffNatDegLePred6
    unfold ArtinGaloisStruct12
    linarith
  · have le := core_arithmetic_le_of_prime_lem_86 E P E'.1 E'.2 e
    simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920, sup_eq_right.2 le, inf_eq_left.2 le, A.convex_measure_eq_lem_6836]
    linarith [hδ P E'.1 E'.2, prop_fld_1244 P]
theorem prime_ne_zero_of_coprime_lem (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem convex_measure_eq_lem_2842 {P : Nat.Primes} (E' : PolynomialRingsNs6 E P) : E'.1.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by
  simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, E'.2.2.2]
def artinGaloisDef_40 (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.PolynomialRingsNs1248 + 1) * (2 * ArtinGaloisStruct12 d E C) +
  (104 * (E.PolynomialRingsNs1248 + 1) ^ 2 * Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) + 2 * (E.PolynomialRingsNs1248 + 1) * ht p)

theorem core_arithmetic_exists_of_coprime_lem_10 {C : ℝ} (hC : d.IsLogPrimeSumExistsPred4 C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.PolynomialRingsNs1248) :
    ∃ ε, CombinatoricsGraphSumsNs2 d ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))
      (fun P (E' : PolynomialRingsNs6 E P) => (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (E.PolynomialRingsNs1248 - j)) ε (artinGaloisDef_40 d E C p) := by
  have hR : 1 ≤ E.PolynomialRingsNs1248 := by omega
  have hH := CoreArithmeticFieldNs48.convex_measure_eq_zero_lem_708 E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := core_arithmetic_exists_lem_208 d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.card_eq_lem_300 _).IsAbsExistsPred156 (matrixDef_46 (j + 1) (j + 1 + 2 * E.PolynomialRingsNs1248)) le_rfl
    (matrix_coeff_lt_lem_2 _ _)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixProdMatrixDef_2 E.submoduleZmodDef_2 E.R) (j + 1) (j + 1 + 2 * E.PolynomialRingsNs1248))
    (one_le_pow₀ (by norm_cast; omega)) (matrix_linear_prop_lem_542 E _ _)
  have L := matrix_linear_le_lem_1738 hj hH p
  rw [show primeDef p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    matrix_linear_eq_lem_11964 E.toData2 E.cast (CombinatoricsGraphSumsNs.prime_ne_zero_of_coprime_lem ℚ hp) hj]
  refine ⟨_, ((h2.IsAbsExistsPred156 (matrixDef_770 p (j + 1)) hM (matrix_linear_prop_lem_2266 p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [artinGaloisDef_40, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have h_eq_hyp_1778 := convex_measure_eq_lem_2842 E E'
    have := matrix_linear_eq_lem_11964 E'.1 E'.2.1 (CombinatoricsGraphSumsNs.prime_ne_zero_of_coprime_lem _ hp) (h_eq_hyp_1778 ▸ hj)
    rw [E'.2.2.2, h_eq_hyp_1778] at this
    exact this
end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
