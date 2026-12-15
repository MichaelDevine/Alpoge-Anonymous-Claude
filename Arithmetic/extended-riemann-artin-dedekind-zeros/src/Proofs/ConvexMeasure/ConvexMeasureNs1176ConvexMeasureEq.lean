module
public import Proofs.ConvexMeasure.ConvexMeasureNs392ConvexMeasureZmod
public import Proofs.ConvexMeasure.FullAbsSumZmod
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1176
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Full

theorem convex_measure_eq_of_zmod_lem_404 {m N : ℕ} [NeZero N] {E : towerBound → Unit × Fin (m + 1) → ZMod N} (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs1134 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem artin_galois_prop_lem_2300 {m N : ℕ} [NeZero N] {E : towerBound → Fin (m + 1) → ZMod N} (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs1134 fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem convex_measure_eq_of_zmod_lem_158 {m N : ℕ} [NeZero N] {E E' : towerBound → Fin (m + 1) → ZMod N} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [mvpoly_poly_eq_lem_28, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem convex_measure_prop_of_prime_lem_32 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : CoreArithmeticNs2422)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_poly_hyp_56 : r < (P : ℕ)) (h_step_hyp_50300 : IsSaturated.CoreArithmeticNs2290 (P : ℕ) n ϖ (absSumZmodDef g f))
    {δ : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h_mem_hyp_1110 : ∀ k ≤ r, IsConvexMeasureLePred118 δ (primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P)
      (primeZmodDef_58 n ϖ r 0 g f P))
    (h0 : ∀ E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (primeZmodDef_58 (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    dist (primeZmodDef_58 n ϖ r 0 g f P E) (primeZmodDef_14 (w := w) n (IsSaturated.IsPolynomialRingsExistsPred124 r (absSumZmodDef g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with h_step_hyp_8038
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E' := convex_measure_eq_of_zmod_lem_404 hE
  have h_le_hyp_14650 : ∀ k ≤ r, IsConvexMeasureLePred118 δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))))
      (IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h7) n ϖ r 0 (absSumZmodDef g f)) := by
    intro k hk E₁ E₂ h12
    have h := h_mem_hyp_1110 k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (convex_measure_eq_of_zmod_lem_158 h12)
    simp only [primeZmodDef_14, primeZmodDef_58, dif_pos h7] at h
    exact h
  have h_deriv_hyp_28 : ∀ F : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 F →
      norm_integral_eq_of_measurable_lem (absDef_564 (IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h7) n ϖ r 0 (absSumZmodDef g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (artin_galois_prop_lem_2300 hF)
    simp only [primeZmodDef_58, dif_pos h7] at h
    exact h
  have hres := ArtinDedekindLSeries.Full.ConvexMeasureNs392.convex_measure_prop_of_zmod_lem_240 (w.sys P h7) w.matrix_linear_mem_lem_64 h7 hr h_poly_hyp_56 hn hϖ h_step_hyp_50300 prop_fld_1244 hδ1 h_le_hyp_14650 h_deriv_hyp_28 h_exp_le_hyp_114
  have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [convex_measure_eq_lem_5852 h_exp_le_hyp_114.1, h_exp_le_hyp_114.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  simp only [primeZmodDef_58, primeZmodDef_14, dif_pos h7]
  rw [hF'] at hres
  exact hres

end ArtinDedekindLSeries.Full.ConvexMeasureNs1176
