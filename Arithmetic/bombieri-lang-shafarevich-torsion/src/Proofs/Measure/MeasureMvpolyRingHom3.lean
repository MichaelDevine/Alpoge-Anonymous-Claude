module
public import Proofs.Measure.MeasureNumberFieldKaehler

public section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private theorem complex_eval_of_mvpoly_lem_3 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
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

private theorem complex_eval_eq_of_mvpoly_lem {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem aux_lem_11528 : auxDef_8571 := by
  intro hAn h_step_1423 g M τ hτ L _ i Q hQ
  have h_step_17389 := complex_eval_of_mvpoly_lem_3 i (fun c z => aux_sym_3667 M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have aux_sym_8036 : ∃ z, eval₂ i (fun c => aux_sym_3667 M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker]
    funext z
    rw [complex_eval_eq_of_mvpoly_lem]
    exact hcon z
  have aux_sym_6647 := h_step_1423 g _ h_step_17389 aux_sym_8036
  rw [ae_iff]
  simpa using aux_sym_6647

end aux_sym_5167.aux_sym_6953
