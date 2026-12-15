import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Fintype (card)

namespace PolynomialRingsNs952

variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hL : CombinatoricsGraphNs518) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem mvpoly_poly_le_lem_90 (hL : CombinatoricsGraphNs518) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (hL : CombinatoricsGraphNs518) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_eq_lem_34 (hL : CombinatoricsGraphNs518) : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem deriv_prop_of_mvpoly_poly_lem_30 (hL : CombinatoricsGraphNs518) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} (hL : CombinatoricsGraphNs518) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → τ) : Bounded2 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem det_card_prop_of_mvpoly_poly_lem_8 (hL : CombinatoricsGraphNs518) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem polynomial_rings_prop_lem_1906 (hL : CombinatoricsGraphNs518) {s r : ℕ} {φ γ : Type} (P : WittSubspaceNs422 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.matrixDef_10 (polynomialRingsDef_908 (γ := γ) (φ := φ)) j l k) := by
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs
  · exact mvpoly_poly_inj_le_lem_8 hL _
  · exact mvpoly_poly_eq_lem_34 hL
  · exact mvpoly_poly_le_lem_90 hL 1

theorem polynomial_rings_prop_lem_582 (hL : CombinatoricsGraphNs518) {s r : ℕ} {φ γ : Type} (P : WittSubspaceNs422 s r φ) (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (polynomialRingsDef_1222 (γ := γ) (φ := φ) P j) :=
  det_card_prop_of_mvpoly_poly_lem_8 hL _ fun _ _ => polynomial_rings_prop_lem_1906 hL P j _ _

theorem polynomial_rings_prop_lem_1554 (hL : CombinatoricsGraphNs518) {s r g : ℕ} {φ : Type} (𝓛 : PolynomialRingsNs116 (Fin s) r)
    (h : 𝓛.PolynomialRingsNs10 g) : Bounded2 (r * (2 * g + r)) (polynomialRingsDef_294 (φ := φ) 𝓛) := by
  unfold polynomialRingsDef_294 matrixDetDerivDef
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1020 hL (det_card_prop_of_mvpoly_poly_lem_8 hL _ fun i j => ?_) _
  exact deriv_prop_of_mvpoly_poly_lem_30 hL (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hL (h.2.2 i) _) _

end PolynomialRingsNs952

open PolynomialRingsNs952 in
theorem polynomial_rings_eq_lem_506 : PolynomialRingsNs952 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 (mvpoly_poly_inj_le_lem_8 hL _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 (mvpoly_poly_inj_le_lem_8 hL _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 (by simpa [IsAbsLtPred12, size] using mvpoly_poly_inj_le_lem_8 hL _)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ (polynomial_rings_prop_lem_582 hL P j)
    nlinarith
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 ?_
    show Bounded2 1 (IsPolynomialRingsLePred192 _ _ _)
    simpa [IsPolynomialRingsLePred192] using mvpoly_poly_inj_le_lem_8 hL _
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ (polynomial_rings_prop_lem_1554 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end Arithmetic2.FixedDegree
