module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

public section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

private theorem analytic_eq_of_mvpoly_poly_lem {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem complex_analytic_eq_of_mvpoly_poly_lem_8 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem complex_analytic_eq_lem_360 : IsSchemesCurvesEqPred258 := by
  intro hAn h_step_hyp_1640 g M τ hτ L _ i Q hQ
  have h_step_hyp_19638 := analytic_eq_of_mvpoly_poly_lem i (fun c z => matrixDef_362 M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have coeff_ne_zero_of_val_lem : ∃ z, eval₂ i (fun c => matrixDef_362 M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [mvpolyPolyIdealDef_176, RingHom.mem_ker]
    funext z
    rw [complex_analytic_eq_of_mvpoly_poly_lem_8]
    exact hcon z
  have witt_subspace_eq_zero_lem_174 := h_step_hyp_1640 g _ h_step_hyp_19638 coeff_ne_zero_of_val_lem
  rw [ae_iff]
  simpa using witt_subspace_eq_zero_lem_174

end Arithmetic2.AbelianHeights
