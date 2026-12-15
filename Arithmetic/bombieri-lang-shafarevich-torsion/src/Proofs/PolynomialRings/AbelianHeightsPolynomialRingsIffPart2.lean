module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ} {L : Type} [Field L]

private theorem polynomial_rings_iff_of_mvpoly_poly_lem_48 (j : L →+* ℂ)
    (f : CoreArithmeticNs3768 g M → (Fin g → ℂ) → ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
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

theorem polynomial_rings_eq_lem_7272 : IsMvpolyPolyMatrixIffPred8 := by
  intro g M L _ i s φ τ τ' σ ε hφ hrel
  have mvpoly_poly_coeff_eq_lem_106 : ((φ : ℂ →+* ℂ)).comp i = s := RingHom.ext hφ
  refine ⟨?_, ?_⟩
  · ext P
    simp only [mvpolyPolyIdealDef_176, mvpolyPolyIdealDef_146, RingHom.mem_ker]
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_48, polynomial_rings_iff_of_mvpoly_poly_lem_48, hrel, MvPolynomial.map_map,
      mvpoly_poly_coeff_eq_lem_106]
    rfl
  · intro y inf_place_fld_8 κ₁ h0 h1
    funext c
    have hc := congrFun h1 c
    rw [h0] at hc
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ] at hc ⊢
    rw [hc]
    ring

end Arithmetic2.AbelianHeights
