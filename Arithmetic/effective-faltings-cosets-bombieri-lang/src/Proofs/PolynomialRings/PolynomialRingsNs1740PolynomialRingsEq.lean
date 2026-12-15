module
public import Proofs.MatrixLinear.PolynomialRingsNs1740Sized2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1740
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (P : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

theorem Sized2.polynomial_rings_ne_zero_of_mvpoly_poly_lem_36 {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    {J : MvPolynomial ι ℤ} (matrix_eq_zero_lem_168 : aeval x J ≠ 0) {N b : ℕ}
    {f : MvPowerSeries T F} (h : Sized2 w J N b f) (hf : f ≠ 0)
    (hnew : ∀ P : MvPolynomial ι ℤ, Bounded2 b P →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) P ≠ 0 →
        aeval x P ≠ 0) :
    MvPowerSeries.constantCoeff f ≠ 0 := by
  obtain ⟨A, hA, hfA⟩ := h
  have hj0 : MvPowerSeries.constantCoeff (aeval w J) = aeval x J := polynomial_rings_eq_of_mvpoly_poly_lem_352 hw0 J
  have hj : IsUnit (aeval w J) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hj0]
    exact matrix_eq_zero_lem_168.isUnit
  have h_step_hyp_3576 : aeval w A ≠ 0 := by
    rw [← hfA]
    exact fun h0 => hf ((hj.pow N).mul_left_eq_zero.mp h0)
  have hfr : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) A ≠ 0 := by
    have mvpoly_poly_coeff_eq_lem_106 : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) A =
        algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w A) := by
      rw [← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact fun h0 => h_step_hyp_3576 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hxA := hnew A hA hfr
  have hc := congrArg MvPowerSeries.constantCoeff hfA
  rw [map_mul, map_pow, hj0, polynomial_rings_eq_of_mvpoly_poly_lem_352 hw0] at hc
  intro h0
  rw [h0, zero_mul] at hc
  exact hxA hc.symm

theorem deriv_eq_lem_406 {σ F : Type} [Field F] {g : MvPowerSeries σ F}
    (hg : MvPowerSeries.constantCoeff g ≠ 0) (f : MvPowerSeries σ F) (t : σ) :
    g ^ 2 * MvPowerSeries.pderiv t (f * g⁻¹) =
      g * MvPowerSeries.pderiv t f - f * MvPowerSeries.pderiv t g := by
  have e : g * g⁻¹ = 1 := MvPowerSeries.mul_inv_cancel g hg
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_inv']
  linear_combination (g * MvPowerSeries.pderiv t f -
    f * MvPowerSeries.pderiv t g * (g * g⁻¹ + 1)) * e

end Corollaries.GeneratedCotangent.PolynomialRingsNs1740
