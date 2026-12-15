import Proofs.PolynomialRings.CPolynomialRingsNs1004
import Proofs.PolynomialRings.PolynomialRingsNs568WittSubspaceEq
set_option autoImplicit false

namespace PolynomialRingsNs1172.C.PolynomialRingsNs568
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem mvpoly_poly_eq_lem_512 (h : g ≤ g') (p : Bounded2 g P) : Bounded2 g' P := (matrixLinearDef_486 σ σ g g' P P).1 h p
theorem mvpoly_poly_eq_lem_1076 : Bounded2 g (0 : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ g g 0 0).2.1
theorem mvpoly_poly_eq_lem_1942 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ 0 0 0 0).2.2.1 i
theorem mvpoly_poly_eq_lem_876 : Bounded2 0 (1 : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem polynomial_rings_eq_lem_5084 (p : Bounded2 g P) (q : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (matrixLinearDef_486 σ σ g g P (-Q)).2.2.2.2.2.1 p ((matrixLinearDef_486 σ σ g g Q Q).2.2.2.2.1 q)
theorem polynomial_rings_eq_lem_4014 (p : Bounded2 g P) (q : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (matrixLinearDef_486 σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem polynomial_rings_eq_lem_4458 (p : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) := (matrixLinearDef_486 σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem mvpoly_poly_eq_lem_2522 (p : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) := (matrixLinearDef_486 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem mvpoly_poly_sum_eq_lem_10 (p : Bounded2 g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (matrixLinearDef_486 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem sum_prod_prop_of_mvpoly_poly_lem_4 [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, Bounded2 g (f i)) :
    Bounded2 (g + card τ) (∑ i, f i) ∧ Bounded2 (card τ * g) (∏ i, f i) :=
  (matrixLinearDef_486 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem det_prop_of_mvpoly_poly_lem_2 [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card τ * (g + card τ)) M.det := (matrixLinearDef_486 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem coeff_eq_of_mvpoly_poly_lem_94 {R : MvPolynomial (σ ⊕ τ) ℤ} (q : Bounded2 g R) (a) : Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (matrixLinearDef_486 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end PolynomialRingsNs1172.C.PolynomialRingsNs568
