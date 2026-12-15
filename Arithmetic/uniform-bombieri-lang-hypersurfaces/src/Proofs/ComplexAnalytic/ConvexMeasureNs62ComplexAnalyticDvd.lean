module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEqPart4
public import Proofs.ComplexAnalytic.CorollariesComplexAnalytic40

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open Polynomial UpperHalfPlane

theorem complex_analytic_dvd_of_analytic_order_lem {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = discrMatrixDef τ) (h0 : discrMatrixDef τ ≠ 0) (h1728 : discrMatrixDef τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (discrMatrixDef (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, h_le_hyp_2628, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have h_ideal_hyp_46 : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have h_eq_hyp_1068 := complex_analytic_eq_lem_832 discr_ne_zero_lem_10 τ
  have h_step_hyp_126 : analyticOrderAt (fun z : ℂ => discrMatrixDef (ofComplex z) - discrMatrixDef τ) (τ : ℂ) = 1 := by
    rw [analytic_order_eq_lem_6 discr_ne_zero_lem_10 τ]
    simp [complexAnalyticDef_40, h0, h1728]
  have hj : AnalyticAt ℂ (fun z : ℂ => discrMatrixDef (ofComplex z)) (τ : ℂ) := by
    convert h_eq_hyp_1068.add (analyticAt_const (v := discrMatrixDef τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (discrMatrixDef (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have h_le_hyp_1082 : analyticOrderAt (fun z : ℂ => (q.map ι).eval (discrMatrixDef (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr h_ideal_hyp_46
  have hsplit : (fun z : ℂ => (c.map ι).eval (discrMatrixDef (ofComplex z))) =
      (fun z : ℂ => discrMatrixDef (ofComplex z) - discrMatrixDef τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (discrMatrixDef (ofComplex z)) := by
    funext z
    conv_lhs => rw [h_le_hyp_2628]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (h_eq_hyp_1068.pow _) hQa, analyticOrderAt_pow h_eq_hyp_1068, h_step_hyp_126, h_le_hyp_1082] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end Corollaries.ConvexMeasureNs62
