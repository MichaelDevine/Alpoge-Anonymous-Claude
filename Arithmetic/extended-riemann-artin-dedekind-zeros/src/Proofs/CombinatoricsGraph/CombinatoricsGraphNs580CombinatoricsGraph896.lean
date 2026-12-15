module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic1774
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs580

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open Classical

theorem combinatorics_graph_prop_lem_896 {c c' : ℕ} {Θ h η : ℝ} {sc : CoreArithmeticNs3364} {n M M' : ℕ} (hs : CoreArithmeticNs2884 c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : LogStruct c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  coreArithmeticDef_1150 := by rw [hn]; exact hs.coreArithmeticDef_1150
  hT := hs.hT
  coeff_eq_lem_930 := hs.coeff_eq_lem_930
  convex_measure_le_lem_2342 := hs.convex_measure_le_lem_2342
  prop_fld_2204 := by rw [hn]; exact hs.prop_fld_2204

theorem log_exp_le_lem_24 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 10000) : Real.exp (logDef_38 η * η) ≤ 2 := by
  have h1 : (logDef_38 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold logDef_38; exact (Int.ceil_lt_add_one _).le
  have h2 : (logDef_38 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (logDef_38 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem log_le_lem_734 {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ logDef_38 η := by
  unfold logDef_38
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem combinatorics_graph_le_lem_298 (a : AbelianHeightsNs136) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 10000) (m : ℕ) :
    AbelianHeightsNs136.wt a η m 0 (logDef_38 η) ≤ m := by
  calc AbelianHeightsNs136.wt a η m 0 (logDef_38 η) ≤ m * (Real.exp (logDef_38 η * η) - 1) :=
        exp_le_lem_526 a ha hη.le m (log_le_lem_734 hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [log_exp_le_lem_24 hη h_le_hyp_6070]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem convex_measure_le_lem_952 (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : AbelianHeightsNs136.IsCoreArithmeticLtPred22 f j k ≤ 1 := by
  unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem card_le_of_log_lem {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold logCardSumDef_2
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_abs_hyp_36 : ∀ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := combinatorics_graph_le_lem_298 (convexMeasureDef_310 m f α) (fun j k => convex_measure_le_lem_952 _ j k) hη h_le_hyp_6070 m
    have hw0 := prime_spectrum_log_le_lem_2 (convexMeasureDef_310 m f α) hη.le m 0 (logDef_38 η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) diff_on_diff_exists_lem_8
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_abs_hyp_36 α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith
