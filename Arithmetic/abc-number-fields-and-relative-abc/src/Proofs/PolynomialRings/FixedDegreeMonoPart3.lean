import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs1750

lemma mono (hB : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB σ σ g g' P P).1 h hP

lemma mvpoly_poly_eq_lem_1280 (hB : CombinatoricsGraphNs518) {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma polynomial_rings_prop_of_mvpoly_poly_lem_346 (hB : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma deriv_prop_of_mvpoly_poly_lem_12 (hB : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma polynomial_rings_prop_of_mvpoly_poly_lem_746 (hB : CombinatoricsGraphNs518) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma card_sum_mem_of_mvpoly_poly_lem_14 (hB : CombinatoricsGraphNs518) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma matrix_linear_le_lem_1138 (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end PolynomialRingsNs1750

open PolynomialRingsNs1750 in
theorem polynomial_rings_eq_lem_6192 : PolynomialRingsNs1750 := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := matrix_linear_le_lem_1138 g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_746 hB (hρ i) _)
  · simp only [mvpolyPolyDef_284, Option.elim]
    refine mono hB ?_ (card_sum_mem_of_mvpoly_poly_lem_14 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_346 hB (polynomial_rings_prop_of_mvpoly_poly_lem_746 hB (deriv_prop_of_mvpoly_poly_lem_12 hB (hρ i) _) _)
        (polynomial_rings_prop_of_mvpoly_poly_lem_346 hB (mvpoly_poly_eq_lem_1280 hB _) (mvpoly_poly_eq_lem_1280 hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
