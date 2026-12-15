module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolySum
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

open Classical in
theorem artin_galois_prop_of_matrix_det_lem_26 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0)
    (h_le_hyp_10888 : 1 ≤ Hn) (diff_on_diff_exists_lem_8 : Real.log Hn ≤ S) (h_eq_hyp_7622 : ht p ≤ Real.log Hn) {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, IsRat d (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.ConvexMeasureNs2124 δ fun P => ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
        (∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
        (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : PrimeZmodPrimeStruct P) → ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F,
          dist (A.primeDef_126 P w) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
  classical
  have h_sum_hyp_258 : mass_2 (A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have h_nat_deg_eq_hyp_32 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_mem_hyp_4110 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have h_step_hyp_14068 : 0 ≤ R := (hy ⟨0, hk⟩).range.convex_measure_le_lem_52 h_sum_hyp_258
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one h_step_hyp_14068
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h_eq_hyp_7540 : ∀ v, ∃ w : A.M.F, A.ConvexMeasureReductionNs2 w ∧ IsConvexMeasureEqPred84 w 1 (R' : ℝ) ∧ d.D w ≤ B v ∧ dist w (y v) ≤ 2 ∧
      |w.integrable_integral_eq_of_tendsto_lem| ≤ 2 := by
    intro v
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := IsRat.convex_measure_prop_lem hA (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨w, h1, h2, h3, by linarith, by linarith⟩
  choose IsMvpolyPolyLtPred22 h_eq_hyp_7792 h_step_hyp_28526 h_mem_hyp_2902 h_step_hyp_314 h_step_hyp_55668 using h_eq_hyp_7540
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (IsMvpolyPolyLtPred22 v) R' := by
    intro v
    obtain ⟨hs, hr⟩ := h_step_hyp_28526 v
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have h_step_hyp_32680 : ∀ v, (matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v)).det = 1 := by
    intro v
    have h1 := (Int.castRingHom ℚ).map_det (submoduleZmodDef_2 v)
    rw [RingHom.mapMatrix_apply, diff_det_eq_of_matrix_lem_6 v] at h1
    simpa [matrixMatrixDef_262] using h1.symm
  obtain ⟨E, h_eq_hyp_752, h_step_hyp_38760, h_log_le_hyp_294, h_le_hyp_1800, h_le_hyp_1616⟩ : ∃ E : MatrixLinearNs110.WittSubspaceNs624 A k, (∀ v, E.z v = IsMvpolyPolyLtPred22 v) ∧ E.submoduleZmodDef_2 = submoduleZmodDef_2 ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v) :=
    ⟨{ g := fun v => matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v)
       det := fun v => by rw [h_step_hyp_32680 v]; exact one_ne_zero
       IsMatrixLePred24 := fun v w hvw h => hap hvw (by
         have h2 : ((submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 : ℤ) : ℚ) = 0 := by
           simp only [matrixMatrixDef_262, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := IsMvpolyPolyLtPred22
       R := fun _ => R'
       int := hint
       submoduleZmodDef_2 := submoduleZmodDef_2
       cast := fun _ => rfl
       one := diff_det_eq_of_matrix_lem_6
       fin := h_eq_hyp_7792
       H := Hn
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have h_step_hyp_39942 : E.MatrixLinearNs2764 (primeDef p) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [primeDef, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_nat_deg_eq_hyp_32 ℚ with h | h
      · exact h h0.1
      · exact h h0.2
    · intro h0
      apply hoff v
      have h2 : ((submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_le_hyp_1616, matrixMatrixDef_262, primeDef] using h0
      exact_mod_cast h2
  set F := E.convex_measure_eq_lem_120 (primeDef p) with hF
  have h_step_hyp_35148 : A.ConvexMeasureReductionNs2 F := MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 (fun v => by rw [show E.toData2.z v = IsMvpolyPolyLtPred22 v from h_eq_hyp_752 v]; exact h_eq_hyp_7792 v) (primeDef p)
  have h_step_hyp_22030 : ConvexMeasureExactNs F E.PolynomialRingsNs1248 := Lift.matrix_linear_le_lem_470 (WittSubspaceNs838.convex_measure_eq_lem_882 E h_step_hyp_39942)
  have h_step_hyp_12258 : F.integrable_integral_eq_of_tendsto_lem = ∑ v, (IsMvpolyPolyLtPred22 v).integrable_integral_eq_of_tendsto_lem := by
    rw [hF, WittSubspaceNs838.sum_eq_lem_2154 E h_step_hyp_39942]; simp only [h_eq_hyp_752]
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R' := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h_le_hyp_1800]
  have h_abs_le_hyp_112 : |F.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [h_step_hyp_12258]
    calc |∑ v, (IsMvpolyPolyLtPred22 v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(IsMvpolyPolyLtPred22 v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => h_step_hyp_55668 v
      _ = 2 * k := by simp [mul_comm]
  have h_finite_hyp_38 := hA.val_fld_4722 E p hp h_step_hyp_39942
  have h_step_hyp_40508 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [h_eq_hyp_752 v]; exact h_mem_hyp_2902 v
  have h_step_hyp_53190 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_le_hyp_2402 : (E.PolynomialRingsNs1248 : ℝ) ≤ S := by rw [h_eq_hyp_1778]; linarith
  have hw := IsRat.matrix_linear_eq_lem_3254 hA h_step_hyp_35148 h_step_hyp_22030
  have h_eq_zero_hyp_146 : (0 : ℝ) ≤ k * (R + 3) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · exact Or.inl (by have := (hy ⟨0, hk⟩).range.convex_measure_le_lem_52 h_sum_hyp_258; positivity)
  have h_lt_hyp_1264 : (0 : ℝ) < Hn := by exact_mod_cast h_le_hyp_10888
  have h_le_hyp_1880 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_10888
  have h_le_hyp_3772 : d.D F ≤ ∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.PolynomialRingsNs1248 : ℝ) = 0 := by rw [h_eq_hyp_1778]; simp
      simp only [h0] at h_finite_hyp_38
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h_finite_hyp_38 ⊢
      linarith
    · have h_step_hyp_14068 : 0 ≤ R := (hy ⟨0, hk⟩).range.convex_measure_le_lem_52 h_sum_hyp_258
      have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h_le_hyp_972 : (2 : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
      have h_le_hyp_630 : (2 : ℝ) ≤ E.PolynomialRingsNs1248 := by rw [h_eq_hyp_1778]; nlinarith only [schemes_curves_mem_lem_272, h_le_hyp_972]
      have h_le_hyp_9498 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [schemes_curves_mem_lem_272, h_step_hyp_14068]
      have h_le_hyp_3454 : (E.PolynomialRingsNs1248 : ℝ) ≤ k * (R + 3) := by rw [h_eq_hyp_1778]; exact h_mem_hyp_4110
      have h_lt_hyp_1198 : (1 : ℝ) ≤ 2 * Hn * (k * (R + 3)) := by
        calc (1 : ℝ) ≤ 2 * 1 * 3 := by norm_num
          _ ≤ 2 * Hn * (k * (R + 3)) := by gcongr
      have h_le_hyp_4022 : 0 ≤ Real.log (2 * Hn * (k * (R + 3))) := Real.log_nonneg h_lt_hyp_1198
      have h_log_le_hyp_776 : Real.log Hn ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log h_lt_hyp_1264 (by nlinarith only [h_le_hyp_1880, h_le_hyp_9498])
      have h_log_hyp_400 : Real.log (2 * Hn * E.PolynomialRingsNs1248) ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hsq : (E.PolynomialRingsNs1248 : ℝ) ^ 2 ≤ (k * (R + 3)) ^ 2 := pow_le_pow_left₀ h_step_hyp_53190 h_le_hyp_3454 2
      have val_fld_5822 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * ht p ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
        have h_le_hyp_11342 : ht p ≤ Real.log (2 * Hn * (k * (R + 3))) := h_eq_hyp_7622.trans h_log_le_hyp_776
        calc (E.PolynomialRingsNs1248 : ℝ) ^ 2 * ht p ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
              mul_le_mul_of_nonneg_left h_le_hyp_11342 (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq h_le_hyp_4022
      have h1x : (1 : ℝ) ≤ 2 * Hn * E.PolynomialRingsNs1248 := by
        calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
          _ ≤ 2 * Hn * E.PolynomialRingsNs1248 := by gcongr
      have val_fld_6406 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * Hn * E.PolynomialRingsNs1248) ≤
          (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
        mul_le_mul hsq h_log_hyp_400 (Real.log_nonneg h1x) (sq_nonneg _)
      have h_step_hyp_4592 : 0 ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by positivity
      rw [h_log_le_hyp_294] at h_finite_hyp_38
      linarith only [h_finite_hyp_38, h_step_hyp_40508, val_fld_5822, val_fld_6406, h_step_hyp_4592]
  refine ⟨F.matrix_linear_eq_lem_3254, hw.mono (by rw [h_eq_hyp_1778]; linarith) h_le_hyp_3772, ?_⟩
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_24526, h_step_hyp_38424⟩ := hA.goodReduction E
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) with hX
  have h_mem_hyp_1612 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have diff_on_diff_exists_lem_8 : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.PolynomialRingsNs1248) = Real.log 2 + Real.log E.H + Real.log E.PolynomialRingsNs1248 := by
          have h_ne_zero_hyp_280 : (0 : ℝ) < E.H := by rw [h_log_le_hyp_294]; exact h_lt_hyp_1264
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_ne_zero_hyp_280.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.PolynomialRingsNs1248 ≤ E.PolynomialRingsNs1248 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [h_log_le_hyp_294]; exact diff_on_diff_exists_lem_8
        linarith
    have h_log_le_hyp_998 : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
      rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by
          have : 0 < E.PolynomialRingsNs1248 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [h_log_le_hyp_294]; exact h_le_hyp_1880
        nlinarith
    have core_arithmetic_prop_lem_2620 : ∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_hyp_53190 h_le_hyp_2402 2
      have h2 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_step_hyp_40508, hB, h2, h3]
    have h_eq_zero_hyp_18 : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := rfl
      _ ≤ 2 * E.PolynomialRingsNs1248 * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 P / δ ^ 2
  have core_arithmetic_eq_zero_lem_46 : ∀ P, 0 ≤ f P := fun P => by have := h_step_hyp_11650 P; positivity
  have h_step_hyp_41832 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.PolynomialRingsNs1248 * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.PolynomialRingsNs1248 / δ ^ 2 * ∑ P ∈ ω.S, IsSumPrimeExistsPred2 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.PolynomialRingsNs1248 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (h_step_hyp_24526 ω.S) (by positivity)
      _ = 16 * E.PolynomialRingsNs1248 * X / δ ^ 2 := by ring
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω f core_arithmetic_eq_zero_lem_46 (K := 1) one_pos h_step_hyp_41832)
    (core_arithmetic_le_lem_4020 hS hδ h_step_hyp_53190 h_le_hyp_2402 h_mem_hyp_1612 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs polynomial_rings_eq_lem_5442 z
  have h_eq_hyp_2212 : 4 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have artin_galois_le_lem_3434 : ∀ v, ((submoduleZmodDef_2 v 0 0 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 ∨ ((submoduleZmodDef_2 v 0 1 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : PrimeZmodPrimeStruct P)) ((Matrix.det_fin_two (submoduleZmodDef_2 v)).symm.trans (diff_det_eq_of_matrix_lem_6 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := core_arithmetic_ne_zero_lem_628 (h_nat_deg_eq_hyp_32 (PrimeZmodPrimeStruct P)) polynomial_rings_eq_lem_5442
  have h_step_hyp_39116 : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, core_arithmetic_eq_lem_23794 (artin_galois_le_lem_3434 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [mvpolyPolySumDef_34, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_step_hyp_4994 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 : ℤ) : PrimeZmodPrimeStruct P) = 0 :=
      (CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) P _).2 hdvd
    push_cast at hm
    apply core_arithmetic_eq_lem_23794 (artin_galois_le_lem_3434 v) (hnd v)
    have hw := hnd w
    simp only [mvpolyPolySumDef_34] at hw
    rcases artin_galois_le_lem_3434 w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((submoduleZmodDef_2 v 0 0 : ℤ) : PrimeZmodPrimeStruct P) * hw - (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd w)).1 * hm + ((submoduleZmodDef_2 v 0 1 : ℤ) : PrimeZmodPrimeStruct P) * hw
  obtain ⟨E', h_exp_le_hyp_114⟩ := E.convex_measure_exists_of_prime_lem_4 P (by rw [h_step_hyp_38760]; exact h_step_hyp_4994)
  have h_step_hyp_34240 : E'.MatrixLinearNs2764 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_nat_deg_eq_hyp_32 (PrimeZmodPrimeStruct P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_step_hyp_39116 v
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, h_step_hyp_38760, matrixMatrixDef_262, mvpolyPolySumDef_34] using this
  have h_step_hyp_5626 : dist (A.primeDef_126 P F) (E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P))) < δ / 2 := by
    have h := (h_step_hyp_38424 P E' h_exp_le_hyp_114).2 p h_step_hyp_34240
    have h0 := dist_nonneg (x := A.primeDef_126 P F) (y := E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)))
    nlinarith only [h, h0, h_eq_hyp_2212, prop_fld_1244]
  let z' : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.primeDef_126 P (IsMvpolyPolyLtPred22 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.primeDef_126 P (IsMvpolyPolyLtPred22 v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_lt_hyp_1960 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s = E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
    rw [convex_measure_eq_lem_7620 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, core_arithmetic_eq_lem_770 E' _ hc0, core_arithmetic_eq_lem_13646 E' h_step_hyp_34240]
    · have := hnd v
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, h_step_hyp_38760, matrixMatrixDef_262, mvpolyPolySumDef_34] using this
    · rw [h_exp_le_hyp_114.2.1 v, hz' v, h_eq_hyp_752 v]
  have h_step_hyp_8962 : mass_2 ((A.res P).M.Sub Unit) = 1 := CoreArithmeticNs24.convex_measure_eq_lem_1214 (A.res P)
  have hGH : dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (A.primeDef_126 P (y v)) (z (nd v)) + 2) := by
    calc dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_lt_hyp_1960]; exact h_step_hyp_5626.le
          · exact sum_eq_zero_lem_60 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
      _ ≤ δ / 2 + ∑ v, (dist (A.primeDef_126 P (y v)) (z (nd v)) + 2) := by
          gcongr with v
          calc dist (A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (z (nd v))
              ≤ dist (A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (A.primeDef_126 P (y v)) + dist (A.primeDef_126 P (y v)) (z (nd v)) :=
                dist_triangle _ _ _
            _ ≤ 2 + dist (A.primeDef_126 P (y v)) (z (nd v)) := by
                gcongr
                exact (convex_measure_le_lem_2554 P _ _).trans (h_step_hyp_314 v)
            _ = dist (A.primeDef_126 P (y v)) (z (nd v)) + 2 := by ring
  have h_abs_sum_le_hyp : (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem = ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem := by
    rw [sum_mem_lem_2038 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_mem_hyp_3636 : dist (A.primeDef_126 P F).matrix_linear_eq_lem_3254 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) +
        |(convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem| := by
    set G := A.primeDef_126 P F
    set H := convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s
    have h1 := FilteredRingGrading.convex_measure_le_lem_2794 h_step_hyp_8962 G.matrix_linear_eq_lem_3254 H
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 h_step_hyp_8962, FilteredRingGrading.convex_measure_eq_zero_lem_532 h_step_hyp_8962] at h1
    have h2 := FilteredRingGrading.abs_le_lem_1176 h_step_hyp_8962 G H
    have h3 := dist_nonneg (x := G.matrix_linear_eq_lem_3254) (y := H.matrix_linear_eq_lem_3254)
    have h4 := dist_nonneg (x := G.matrix_linear_eq_lem_3254) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have core_arithmetic_eq_lem_23628 := abs_nonneg H.integrable_integral_eq_of_tendsto_lem
    have h7 := sq_abs H.integrable_integral_eq_of_tendsto_lem
    have hb2 : dist G.matrix_linear_eq_lem_3254 H.matrix_linear_eq_lem_3254 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have matrix_linear_eq_lem_2406 : dist G.matrix_linear_eq_lem_3254 H ^ 2 ≤ (dist G H + |H.integrable_integral_eq_of_tendsto_lem|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, core_arithmetic_eq_lem_23628]
    nlinarith only [matrix_linear_eq_lem_2406, h4, h5, core_arithmetic_eq_lem_23628]
  calc dist (A.primeDef_126 P F.matrix_linear_eq_lem_3254) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.primeDef_126 P F).matrix_linear_eq_lem_3254 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.core_arithmetic_eq_zero_lem_838]
    _ ≤ dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) +
        |(convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem| := h_mem_hyp_3636
    _ ≤ δ / 2 + ∑ v, (dist (A.primeDef_126 P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
        rw [h_abs_sum_le_hyp] at *
        linarith
    _ ≤ ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end AnalyticZeroFree
