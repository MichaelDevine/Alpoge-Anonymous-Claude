module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

variable {F : Type} [Field F]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1254 (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem AbelianHeightsNs180.polynomial_rings_eq_zero_lem_270 {δ : ℕ} (f : AbelianHeightsNs180 F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have witt_subspace_eq_zero_lem_174 := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1254]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [AbelianHeightsNs180.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun witt_subspace_eq_zero_lem_174 e
  simpa using he

theorem polynomial_rings_eq_lem_1402 : PolynomialRingsStruct266 := fun _ _ _ f x hx hlift => hx (f.polynomial_rings_eq_zero_lem_270 x hlift)

end Arithmetic2.PolynomialRingsNs518
