module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart19

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

def IsMvpolyPolyMatrixExistsPred146 : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : CoreArithmeticNs3768 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (matrixMatrixDef_128 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixMatrixDef_128 N τ z

theorem polynomial_rings_mem_of_mvpoly_poly_lem_254 {g M : ℕ}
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

theorem polynomial_rings_eq_lem_772 (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred146) : IsMvpolyPolyMatrixExistsPred12 := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_step_hyp_5954 g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (polynomial_rings_mem_of_mvpoly_poly_lem_254 hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [matrixMatrixDef_128] using congrFun hz c

end Arithmetic2.AbelianHeights
