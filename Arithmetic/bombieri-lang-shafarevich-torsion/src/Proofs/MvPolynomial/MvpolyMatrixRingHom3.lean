module
public import Proofs.MvPolynomial.MvpolyMatrixComplex37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

def mvpolyMatrixComplexDef_49 : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ y : aux_sym_10374 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (aux_sym_10374 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (matrixComplexDef_77 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixComplexDef_77 N τ z

theorem ring_hom_complex_mem_of_mvpoly_lem_2 {g M : ℕ}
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

theorem aux_lem_3733 (h_step_5210 : mvpolyMatrixComplexDef_49) : mvpolyMatrixRingHomDef_4 := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_step_5210 g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (ring_hom_complex_mem_of_mvpoly_lem_2 hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [matrixComplexDef_77] using congrFun hz c

end aux_sym_5167.aux_sym_6953
