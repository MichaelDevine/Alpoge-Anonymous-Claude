module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart19

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_250 {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ}
    (hG : ∀ z, eval (matrixMatrixDef_128 M τ z) G = 0) :
    G ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M := by
  rw [mvpolyPolyIdealDef_176, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => matrixDef_362 M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, matrixMatrixDef_128, Function.comp_def] using
    h.trans (hG z)

theorem polynomial_rings_eq_lem_6350 : IsPolynomialRingsEqPred1364 := by
  intro h_step_hyp_5954 g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_step_hyp_5954 g M (Nat.le_of_dvd hM hdvd)
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (polynomial_rings_mem_of_mvpoly_poly_lem_250 hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [matrixMatrixDef_128] using congrFun hz c

end Arithmetic2.AbelianHeights
