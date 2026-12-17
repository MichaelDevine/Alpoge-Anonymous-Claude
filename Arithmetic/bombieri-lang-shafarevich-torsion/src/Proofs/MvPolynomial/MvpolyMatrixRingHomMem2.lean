module
public import Proofs.MvPolynomial.MvpolyMatrixComplex37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private lemma ring_hom_complex_mem_of_mvpoly_lem {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (aux_sym_10374 g M) ℂ}
    (hG : ∀ z, eval (matrixComplexDef_77 M τ z) G = 0) :
    G ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M := by
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => aux_sym_3667 M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, matrixComplexDef_77, Function.comp_def] using
    h.trans (hG z)

theorem aux_lem_28354 : auxDef_11520 := by
  intro h_step_5210 g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_step_5210 g M (Nat.le_of_dvd hM hdvd)
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (ring_hom_complex_mem_of_mvpoly_lem hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [matrixComplexDef_77] using congrFun hz c

end aux_sym_5167.aux_sym_6953
