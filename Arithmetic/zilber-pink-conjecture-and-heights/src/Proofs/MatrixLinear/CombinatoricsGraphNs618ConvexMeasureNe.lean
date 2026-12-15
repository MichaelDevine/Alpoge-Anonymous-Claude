module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ArtinGaloisMatrix

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}


private theorem convex_measure_ne_zero_lem_80 {K : Type} [Field K] (s : OnePoint K) : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  | coe a => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]

theorem matrix_linear_ne_zero_lem_246 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 t).2 - (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, sub_eq_zero] using hab

theorem matrix_linear_dvd_of_prime_inj_lem {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (P : Nat.Primes) (nd : Fin k → OnePoint (PrimeZmodPrimeStruct P))
    (hnd : Function.Injective nd) (artin_galois_le_lem_3434 : ∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 w 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 w 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 w 0 0 : ℤ) : PrimeZmodPrimeStruct P) = 0 :=
    (CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have diff_det_eq_of_matrix_lem_6 : ((E.submoduleZmodDef_2 v).det : PrimeZmodPrimeStruct P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  push_cast at diff_det_eq_of_matrix_lem_6
  have hx := artin_galois_le_lem_3434 v
  have hy := artin_galois_le_lem_3434 w
  simp only [mvpolyPolySumDef_34] at hx hy
  set a0 : PrimeZmodPrimeStruct P := (E.submoduleZmodDef_2 v 0 0 : PrimeZmodPrimeStruct P)
  set a1 : PrimeZmodPrimeStruct P := (E.submoduleZmodDef_2 v 0 1 : PrimeZmodPrimeStruct P)
  set matrix_linear_eq_lem_4104 : PrimeZmodPrimeStruct P := (E.submoduleZmodDef_2 w 0 0 : PrimeZmodPrimeStruct P)
  set mvpoly_poly_eq_lem_1986 : PrimeZmodPrimeStruct P := (E.submoduleZmodDef_2 w 0 1 : PrimeZmodPrimeStruct P)
  set x := ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)
  set y := ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd w)
  have hb : matrix_linear_eq_lem_4104 ≠ 0 ∨ mvpoly_poly_eq_lem_1986 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h_deg_hyp_22 : ((E.submoduleZmodDef_2 w).det : PrimeZmodPrimeStruct P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at h_deg_hyp_22
    push_cast at h_deg_hyp_22
    have : (E.submoduleZmodDef_2 w 0 0 : PrimeZmodPrimeStruct P) = 0 := hcon.1
    have : (E.submoduleZmodDef_2 w 0 1 : PrimeZmodPrimeStruct P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : matrix_linear_eq_lem_4104 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : mvpoly_poly_eq_lem_1986 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := matrix_linear_ne_zero_lem_246 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have polynomial_rings_lt_lem_106 : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, polynomial_rings_lt_lem_106] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

def IsLogPrimeInjEqZeroPred {k : ℕ} (d : ConvexMeasureNs62 A) (E : MatrixLinearNs110.WittSubspaceNs624 A k) : ℝ :=
  2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248))

open Classical in
theorem prime_inj_ne_zero_lem (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (PrimeZmodPrimeStruct P)), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.primeDef_126 P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : ℚ × ℚ), p ≠ 0 →
        norm_integral_eq_of_measurable_lem ((E.h A.mass).convex_measure_eq_lem_120 p) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.ConvexMeasureNs2124 (2 * IsLogPrimeInjEqZeroPred d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.primeDef_126 P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : ℚ × ℚ), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((E.h A.mass).convex_measure_eq_lem_120 p) ^ 2 + 1 := by
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, hsum, h_step_hyp_26672⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (PrimeZmodPrimeStruct P)), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.primeDef_126 P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : ℚ × ℚ), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = norm_integral_eq_of_measurable_lem ((E.h A.mass).convex_measure_eq_lem_120 p) ^ 2 + 2 * IsSumPrimeExistsPred2 P := by
    intro P nd hnd artin_galois_le_lem_3434 z hz s p hp
    obtain ⟨E', h_exp_le_hyp_114⟩ := E.convex_measure_exists_of_prime_lem_4 P (matrix_linear_dvd_of_prime_inj_lem E P nd hnd artin_galois_le_lem_3434)
    have h1 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s = E'.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) := by
      refine convex_measure_eq_lem_7620 (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := artin_galois_le_lem_3434 v
        simp only [mvpolyPolySumDef_34] at this
        simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, matrixMatrixDef_262, Matrix.map_apply]
        exact this
      · intro v; rw [h_exp_le_hyp_114.2.1 v, hz v]
    rw [h1]
    exact (h_step_hyp_26672 P E' h_exp_le_hyp_114).1 p (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) hp (convex_measure_ne_zero_lem_80 s)
  refine ⟨fun P nd hnd artin_galois_le_lem_3434 z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd artin_galois_le_lem_3434 z hz s p hp]
    linarith [h_step_hyp_11650 P]
  · unfold ConvexMeasureNs10.ConvexMeasureNs2124
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.primeDef_126 P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : ℚ × ℚ), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((E.h A.mass).convex_measure_eq_lem_120 p) ^ 2 + 1 with hF
    have h_eq_hyp_6070 : ∀ P ∈ F, 1 < 2 * IsSumPrimeExistsPred2 P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd artin_galois_le_lem_3434 z hz s p hp
      rw [key P nd hnd artin_galois_le_lem_3434 z hz s p hp]
      linarith
    have hΛ := ω.val_fld_550
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * IsSumPrimeExistsPred2 P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.log_card_sum_le_lem_54 P hS
            _ ≤ 2 * IsSumPrimeExistsPred2 P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [h_eq_hyp_6070 P hP]
      _ = 2 * (∑ P ∈ F, IsSumPrimeExistsPred2 P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * IsLogPrimeInjEqZeroPred d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold IsLogPrimeInjEqZeroPred
          linarith


end AnalyticZeroFree
