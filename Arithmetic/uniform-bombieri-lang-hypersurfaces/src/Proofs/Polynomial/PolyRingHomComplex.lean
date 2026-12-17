module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Analytic.ComplexAnalyticDeriv7
public import Proofs.Matrix.MatrixDetZmod7

@[expose] public section

namespace AuxNs3019.AuxNs273


open Polynomial UpperHalfPlane

theorem of_poly_ring_hom_lem_15 {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = aux_sym_10519 τ) (h0 : aux_sym_10519 τ ≠ 0) (h1728 : aux_sym_10519 τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (aux_sym_10519 (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, h_step_9736, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have h_step_14307 : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have h_step_6214 := complex_analytic_lem_122 aux_lem_11461 τ
  have h_step_97 : analyticOrderAt (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ) (τ : ℂ) = 1 := by
    rw [complex_eq_lem_505 aux_lem_11461 τ]
    simp [auxDef_3303, h0, h1728]
  have hj : AnalyticAt ℂ (fun z : ℂ => aux_sym_10519 (ofComplex z)) (τ : ℂ) := by
    convert h_step_6214.add (analyticAt_const (v := aux_sym_10519 τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (aux_sym_10519 (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have h_step_3913 : analyticOrderAt (fun z : ℂ => (q.map ι).eval (aux_sym_10519 (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr h_step_14307
  have hsplit : (fun z : ℂ => (c.map ι).eval (aux_sym_10519 (ofComplex z))) =
      (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (aux_sym_10519 (ofComplex z)) := by
    funext z
    conv_lhs => rw [h_step_9736]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (h_step_6214.pow _) hQa, analyticOrderAt_pow h_step_6214, h_step_97, h_step_3913] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end AuxNs3019.AuxNs273
