import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E.CoreArithmeticNs3364 (IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem log_le_of_prime_lem_8 {A : ConvexMeasureReductionNs} {c : ℝ} (hL : CoreArithmeticNs134 A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 p = 0) {T T' : A.M.Sub Unit} (IsPolyCoeffNatDegLePred6 : A.deg_ne_lem T' = A.deg_ne_lem T) :
    A.MatrixLinearNs1182 q p T - Real.log (q : ℕ) * (√(ConvexMeasureNs2062.convexMeasureDef_34 T T') * dist p Chain2.o) ≤ A.MatrixLinearNs1182 q p T' := by
  have h := (hL.twist.IsSumZmodLePred8 q p p hp hp).2.2 T T'
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 diff_on_diff_exists_lem_8
  rw [mul_sub] at hb
  simp only [ConvexMeasureReductionNs.MatrixLinearNs1182, IsPolyCoeffNatDegLePred6]
  linarith

private theorem log_le_of_prime_lem_20 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.coreArithmeticDef_1504 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.core_arithmetic_le_lem_4584 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h_dvd_hyp_98 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_eq_hyp_8048 := (hN.core_arithmetic_le_lem_4584 8).ne'
  have h_eq_hyp_3808 := (hN.core_arithmetic_le_lem_4584 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg diff_on_diff_exists_lem_8 hr0) (by have := hN.core_arithmetic_le_lem_4584 15; positivity)
    _ = K.coreArithmeticDef_1504 7 * K.J := by
        rw [CoreArithmeticNs104.coreArithmeticDef_1504, CoreArithmeticNs104.lam, h_dvd_hyp_98]
        field_simp

private theorem core_arithmetic_le_lem_720 (absDef_436 : CoreArithmeticNs3946) {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ) (hN : K.CoreArithmeticNs1444)
    (hS : WittSubspaceNs8 K dep τ) {T T' : A.M.Sub Unit} {U : coreArithmeticDef_328 K dep}
    (h : a.MatrixLinearNs310 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.MatrixLinearNs310 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (absDef_436 a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_le_hyp_4054 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.core_arithmetic_le_lem_4584 32) (hN.core_arithmetic_le_lem_48 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.core_arithmetic_le_lem_16 zero_le_one (by norm_num)
  have h_le_hyp_10858 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.core_arithmetic_le_lem_4584 30) (hN.core_arithmetic_le_lem_48 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.core_arithmetic_le_lem_4584 32)).le
  linarith

private theorem core_arithmetic_le_lem_3636 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) :
    K.coreArithmeticDef_1504 4 * K.J + K.coreArithmeticDef_1504 7 * K.J + K.coreArithmeticDef_1504 10 * K.J ≤ K.coreArithmeticDef_1504 2 * K.J := by
  have h1 := hN.convex_measure_le_lem_3740 (i := 4) (j := 7) (by norm_num)
  have h2 := hN.convex_measure_le_lem_3740 (i := 7) (j := 10) (by norm_num)
  have h3 := hN.core_arithmetic_le_lem_574 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.convex_measure_lt_lem_126 4
  have h := mul_le_mul_of_nonneg_right (show K.coreArithmeticDef_1504 4 + K.coreArithmeticDef_1504 7 + K.coreArithmeticDef_1504 10 ≤ K.coreArithmeticDef_1504 2 by linarith)
    hN.core_arithmetic_le_lem_4924.le
  rw [add_mul, add_mul] at h
  exact h

theorem core_arithmetic_eq_lem_14240 : IsCoreArithmeticEqPred694 := by
  intro _ absDef_436 absMeasurableDef A n ι _ _ K dep τ a hN hS V z x hz hx h_mem_hyp_3830
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350
  set l := V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have h_step_hyp_62602 : -(K.coreArithmeticDef_1504 4 * K.J) ≤ A.MatrixLinearNs1182 a.q a.Λ T₀ := V.matrix_linear_eq_zero_lem_1696 _ _ _ hb
  have hadm : ∀ w, a.ConvexMeasureNs1540 w → IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_step_hyp_52470 : a.ConvexMeasureNs1540 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := absMeasurableDef a hN hS V
  have matrix_linear_le_lem_796 : ∀ T, A.convexMeasureDef_344 (a.mv 0) T = T := fun T => by
    rw [a.convex_measure_eq_zero_lem_490]
    exact A.arithmeticAction.one Unit T
  have h_step_hyp_38392 : A.ConvexMeasureNs104 T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.prop_fld_1470 0 (hadm 0 h_step_hyp_52470))).1.1
    rwa [matrix_linear_le_lem_796] at this
  have hinv : ∀ g : SchemesCurvesNs400, A.MatrixLinearNs1182 a.q (g • a.Λ) (A.convexMeasureDef_344 g T₀) = A.MatrixLinearNs1182 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_step_hyp_38392
  have IsPolyCoeffNatDegLePred6 : ∀ g : SchemesCurvesNs400, A.deg_ne_lem (A.convexMeasureDef_344 g T₀) = A.deg_ne_lem T₀ := fun g => A.convex_measure_eq_lem_1986 g h_step_hyp_38392
  have hvol : ∀ g : SchemesCurvesNs400, (A.mvpoly_poly_coeff_ne_zero_lem a.q).convex_measure_eq_lem_7024 (g • a.Λ) = 0 :=
    fun g => (A.witt_subspace_eq_lem_2598 a.q g a.Λ).1.trans a.convex_measure_eq_lem_7024
  have hsum := core_arithmetic_le_lem_3636 hN
  have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
  have h_eq_hyp_7116 := hN.convex_measure_lt_lem_126 7
  have h_eq_hyp_4850 := hN.convex_measure_lt_lem_126 10
  have h_eq_hyp_4696 := mul_pos h_eq_hyp_4850 matrix_eq_zero_lem_168
  change -(K.coreArithmeticDef_1504 2 * K.J) ≤ A.MatrixLinearNs1182 a.q (a.mv z • a.Λ) (A.convexMeasureDef_344 (a.mv x.y) T₀)
  rcases h_mem_hyp_3830 with hy | ⟨hy, hst⟩ | ⟨h_step_hyp_21172, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, matrix_linear_le_lem_796]
    have val_fld_5822 := (hv1 (a.mv z) z x.s x.t l hW (a.prop_fld_1470 z (hadm z hz))).2 hst
    have val_fld_2864 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.prop_fld_1470 0 (hadm 0 h_step_hyp_52470))).2 hst
    rw [matrix_linear_le_lem_796] at val_fld_2864
    have hd : ConvexMeasureNs2062.convexMeasureDef_34 (A.convexMeasureDef_344 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      core_arithmetic_le_lem_720 absDef_436 a hN hS val_fld_5822 val_fld_2864
    have hc := log_le_of_prime_lem_8 hL (hvol (a.mv z)) (T := A.convexMeasureDef_344 (a.mv z) T₀) (T' := T₀)
      (IsPolyCoeffNatDegLePred6 (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) Chain2.o = dist a.Λ Chain2.o := by
      calc dist (a.mv z • a.Λ) Chain2.o = dist (a.mv z • a.Λ) (a.mv z • (Chain2.o : A.X a.q)) := by
            rw [(A.witt_subspace_eq_lem_2598 a.q (a.mv z) Chain2.o).2]
        _ = dist a.Λ Chain2.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) Chain2.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.IsSumZmodLePred8
    have hm : Real.log (a.q : ℕ) * (√(ConvexMeasureNs2062.convexMeasureDef_34 (A.convexMeasureDef_344 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) Chain2.o) ≤ K.coreArithmeticDef_1504 7 * K.J := log_le_of_prime_lem_20 hN hd dist_nonneg hlip
    clear hv1 val_fld_5822 val_fld_2864 hlip hdist hinv IsPolyCoeffNatDegLePred6 hvol matrix_linear_le_lem_796 h_step_hyp_38392
    linarith
  · rw [h_step_hyp_21172, a.convex_measure_eq_zero_lem_490, one_smul]
    obtain ⟨h, h_nat_deg_le_hyp_12, hoff⟩ := a.small x.y polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_eq_hyp_1070 := (hv1 h x.y x.s x.t l hW hoff).1
    have h_step_hyp_8726 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.prop_fld_1470 x.y (hadm _ hxa))).1
    have hd : ConvexMeasureNs2062.convexMeasureDef_34 (A.convexMeasureDef_344 h T₀) (A.convexMeasureDef_344 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      core_arithmetic_le_lem_720 absDef_436 a hN hS h_eq_hyp_1070 h_step_hyp_8726
    have hc := log_le_of_prime_lem_8 hL a.convex_measure_eq_lem_7024 (T := A.convexMeasureDef_344 h T₀) (T' := A.convexMeasureDef_344 (a.mv x.y) T₀)
      ((IsPolyCoeffNatDegLePred6 (a.mv x.y)).trans (IsPolyCoeffNatDegLePred6 h).symm)
    have hm := log_le_of_prime_lem_20 hN hd dist_nonneg a.IsSumZmodLePred8
    have matrix_linear_mem_of_ideal_lem_42 := (hL.twist.IsSumZmodLePred8 a.q a.Λ (h • a.Λ) a.convex_measure_eq_lem_7024 (hvol h)).1 (A.convexMeasureDef_344 h T₀)
    rw [hinv, dist_comm] at matrix_linear_mem_of_ideal_lem_42
    have h_cont_hyp_126 := (abs_le.1 matrix_linear_mem_of_ideal_lem_42).1
    clear hv1 h_eq_hyp_1070 h_step_hyp_8726 hoff hinv IsPolyCoeffNatDegLePred6 hvol matrix_linear_le_lem_796 h_step_hyp_38392 matrix_linear_mem_of_ideal_lem_42
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
