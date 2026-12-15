module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.MatrixLinear.MatrixLinearNs2048CoeffProdNe
public import Proofs.ArtinGalois.MatrixLinearNs2048CombinatoricsGraphEq
public import Proofs.ArtinGalois.FieldWittSubspace960
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart10
public import Proofs.ArtinGalois.FieldSumEq1818
public import Proofs.ArtinGalois.FieldCoreArithmetic2710
public import Proofs.ArtinGalois.ArtinGaloisNs2278SumMem1476
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666

namespace ConvexMeasureNs392
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) {k : ℕ}

theorem artin_galois_eq_lem_2272 (E : h.ArtinGaloisNs1830 k) (R : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R) :
    artinGaloisDef_1432 h E E.z R = ArtinGaloisNs1896.polyDef_126 E (fun _ => 1) (R : ℤ) (artin_galois_le_lem_2990 k R) := by
  rw [artin_galois_eq_lem_8622 h E E.z R hz]
  simp only [ArtinGaloisNs1896.polyDef_126, ArtinGaloisNs1896.artinGaloisDef_416, artinGaloisDef_408, Nat.cast_one, mul_one]

theorem artin_galois_prop_lem_1694 (E : h.ArtinGaloisNs1830 k) (R : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R) : h.W.ConvexMeasureNs104 (polynomialRingsDef_682 h E E.z R) := by
  have hw : h.W.ConvexMeasureNs104 (artinGaloisDef_1432 h E E.z R) := by
    rw [artin_galois_eq_lem_2272 h E R hz]
    exact ArtinGaloisNs1896.sum_eq_lem_1818 E _ _ _
  unfold polynomialRingsDef_682
  exact CoreArithmeticNs170.ConvexMeasureNs104.comap _ hw

theorem artin_galois_eq_lem_4132 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (R : ℕ)
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    ArtinGaloisNs1896.convexMeasureDef_810 h i (ArtinGaloisNs1896.polyDef_126 E (fun _ => 1) (R : ℤ) r) =
      (E.convex_measure_eq_lem_120 (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := ArtinGaloisNs1896.artin_galois_eq_lem_1186 E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := ArtinGaloisNs1896.ArtinGaloisNs1528.sum_eq_lem_1948 E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [ArtinGaloisNs1896.convexMeasureDef_810, hte, ArtinGaloisNs1896.matrix_eq_lem_1866]

theorem sum_mem_lem_1850 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (R : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R) :
    ∑ i ∈ Finset.range (artin_galois_le_lem_2990 k R), h.sumDef_304 (ArtinGaloisNs1896.convexMeasureDef_810 h i (polynomialRingsDef_682 h E E.z R)) = -h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) := by
  let E' : h.ArtinGaloisNs1830 k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.MatrixLinearNs2764 (0, 1) := h₀
  have h_step_hyp_26934 : E'.convex_measure_eq_lem_120 (0, 1) = E.convex_measure_eq_lem_120 (0, 1) := ArtinGaloisNs1896.ArtinGaloisNs1528.core_arithmetic_eq_lem_16650 E (fun _ => R) hz h₀
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = k * R := by simp [E', ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have h_eq_hyp_7622 := ArtinGaloisNs2278.sum_mem_lem_1476 h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E'.toData2 h₀', h_step_hyp_26934, h_eq_hyp_1778] at h_eq_hyp_7622
  have matrix_linear_eq_lem_13028 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (artin_galois_le_lem_2990 k R), h.sumDef_304 (ArtinGaloisNs1896.convexMeasureDef_810 h i (polynomialRingsDef_682 h E E.z R)) =
      h.sumDef_304 ((E.convex_measure_eq_lem_120 (0, 1)).step (((k * R : ℕ) : ℝ) - ((artin_galois_le_lem_2990 k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [matrix_linear_eq_lem_5956 h E h₀ E.z R i, artin_galois_eq_lem_2272 h E R hz, artin_galois_eq_lem_4132 h E h₀ R matrix_linear_eq_lem_13028 (Finset.mem_range.1 hi)]
  have h_step_hyp_32208 := Finset.sum_range_reflect
    (fun j : ℕ => h.sumDef_304 ((E.convex_measure_eq_lem_120 (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (artin_galois_le_lem_2990 k R)
  try dsimp only at h_step_hyp_32208
  rw [Finset.sum_congr rfl hgr, h_step_hyp_32208, h_eq_hyp_7622, Finset.sum_neg_distrib, neg_neg]
  rw [show artin_galois_le_lem_2990 k R = 2 * (k * R) by unfold artin_galois_le_lem_2990; ring]

theorem log_abs_le_lem_158 (k R : ℕ) (hR : 1 ≤ R) :
    ((artin_galois_le_lem_2990 k R : ℕ) : ℝ) * (Nat.clog 2 (artin_galois_le_lem_2990 k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [artin_galois_le_lem_2990]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_eq_hyp_6198 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have h_norm_abs_le_hyp : ((artin_galois_le_lem_2990 k R : ℕ) : ℝ) = 2 * k * R := by simp [artin_galois_le_lem_2990]
  have norm_le_lem_480 : 1 < artin_galois_le_lem_2990 k R := by
    unfold artin_galois_le_lem_2990
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (artin_galois_le_lem_2990 k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) norm_le_lem_480
    have deriv_coeff_nat_deg_le_lem_6 : 2 ^ Nat.clog 2 (artin_galois_le_lem_2990 k R) ≤ 2 * artin_galois_le_lem_2990 k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (artin_galois_le_lem_2990 k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (artin_galois_le_lem_2990 k R) = (Nat.clog 2 (artin_galois_le_lem_2990 k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have h_le_hyp_13304 : (2 : ℝ) ^ Nat.clog 2 (artin_galois_le_lem_2990 k R) ≤ 2 * (2 * k * R) := by
      rw [← h_norm_abs_le_hyp]; exact_mod_cast deriv_coeff_nat_deg_le_lem_6
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_le_hyp_13304
  have h_log_le_hyp_508 : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have h_le_hyp_916 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170]
      exact mul_le_mul_of_nonneg_left h_eq_hyp_6198 hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((artin_galois_le_lem_2990 k R : ℕ) : ℝ) * (Nat.clog 2 (artin_galois_le_lem_2990 k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (artin_galois_le_lem_2990 k R) : ℝ) * Real.log 2) := by rw [h_norm_abs_le_hyp]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans h_log_le_hyp_508) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end ConvexMeasureNs392

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_le_lem_1490 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ArtinGaloisNs1830 k), E.H ≤ H → E.MatrixLinearNs2764 (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R) →
      h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) ≤ -h.sumDef_304 (polynomialRingsDef_682 h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk polynomial_rings_mem_of_mvpoly_poly_lem_170.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := ConvexMeasureNs392.sum_mem_lem_1850 h E h₀ R hz
    have h_eq_hyp_4292 := ArtinGaloisNs1896.ArtinGaloisNs244.log_sum_le_lem_150 (ConvexMeasureNs392.artin_galois_prop_lem_1694 h E R hz)
    have hm := ConvexMeasureNs392.log_abs_le_lem_158 k R hR
    rw [hsum] at h_eq_hyp_4292
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
