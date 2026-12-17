module
public import Proofs.Measure.MeasurableMeasureIntegral17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ} {L : Type} [Field L]

private theorem complex_eval_iff_of_mvpoly_lem_2 (j : L →+* ℂ)
    (f : aux_sym_10374 g M → (Fin g → ℂ) → ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P = 0 ↔
      ∀ z, eval (fun c => f c z) (P.map j) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) = j := RingHom.ext fun _ => rfl
  rw [h3] at h2
  rw [MvPolynomial.eval_map]
  exact Iff.of_eq (congrArg (· = 0) h2)

theorem aux_lem_32569 : mvpolyMatrixRingHomDef_19 := by
  intro g M L _ i s φ τ τ' σ ε hφ hrel
  have aux_sym_5060 : ((φ : ℂ →+* ℂ)).comp i = s := RingHom.ext hφ
  refine ⟨?_, ?_⟩
  · ext P
    simp only [mvpolyMatrixIdealDef_10, mvpolyMatrixIdealDef_7, RingHom.mem_ker]
    rw [complex_eval_iff_of_mvpoly_lem_2, complex_eval_iff_of_mvpoly_lem_2, hrel, MvPolynomial.map_map,
      aux_sym_5060]
    rfl
  · intro y aux_sym_6518 κ₁ h0 h1
    funext c
    have hc := congrFun h1 c
    rw [h0] at hc
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ] at hc ⊢
    rw [hc]
    ring

end aux_sym_5167.aux_sym_6953
