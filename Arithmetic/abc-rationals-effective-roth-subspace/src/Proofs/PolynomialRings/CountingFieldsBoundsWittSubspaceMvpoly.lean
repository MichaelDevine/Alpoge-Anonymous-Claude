import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace PolynomialRingsNs1132

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ g g' P P).1 h hP

def mvpolyPolyDef_320 {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_608 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, Bounded2 g (x p)) :
    Bounded2 (g + 1 + card σ) (mvpolyPolyDef_320 x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      Bounded2 (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ :=
        witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (h_eq_hyp_9790 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem schemes_curves_eq_of_mvpoly_poly_lem {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_rings_eq_lem_4686 {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    MatrixLinearNs188.coeffDef_2 (f ∘ z) = f ∘ MatrixLinearNs188.coeffDef_2 z := by
  funext i
  simp only [MatrixLinearNs188.coeffDef_2, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem mvpoly_poly_eq_lem_2306 {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem sum_eq_lem_678 {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ MatrixLinearNs188.coeffDef_2 z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (mvpolyPolyDef_320 x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [mvpolyPolyDef_320, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, schemes_curves_eq_of_mvpoly_poly_lem]

theorem core_arithmetic_le_lem_76 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.abelian_heights_le_lem_2 h₀) (by norm_num)

end PolynomialRingsNs1132

open PolynomialRingsNs1132 in
theorem polynomial_rings_eq_lem_3200 : MatrixLinearNs188.PolynomialRingsNs1132 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 G G' hG maps g d σ _ x hd hx
  have hH : Bounded2 (2 * g + 1) (mvpolyPolyDef_320 x) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_608 witt_subspace_eq_of_mvpoly_poly_lem_350 x hx)
  obtain ⟨R, hR, zmodDef_48⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (mvpolyPolyDef_320 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, matrix_linear_eq_lem_10524, -⟩ :=
      witt_subspace_eq_of_mvpoly_poly_lem_350 σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (core_arithmetic_le_lem_76 hG g) (matrix_linear_eq_lem_10524 R hR α)
  · have hy : (Sum.elim X (C ∘ MatrixLinearNs188.coeffDef_2 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      MatrixLinearNs188.coeffDef_2 (C ∘ z) := by
      rw [polynomial_rings_eq_lem_4686]; rfl
    have h := zmodDef_48 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ MatrixLinearNs188.coeffDef_2 z)) hy
    rw [mvpoly_poly_eq_lem_2306] at h
    simp only [sum_eq_lem_678] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
