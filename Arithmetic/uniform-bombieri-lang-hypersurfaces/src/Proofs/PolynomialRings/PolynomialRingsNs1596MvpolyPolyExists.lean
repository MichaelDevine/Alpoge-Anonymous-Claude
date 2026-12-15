module
public import Proofs.ArtinGalois.PolynomialRingsNs1596MvpolyPolyEq
public import Proofs.PolynomialRings.PolynomialRingsNs1596CoeffLeMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1596WittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem mvpoly_poly_exists_lem_90 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : IsWittSubspaceLePred192 g₁ P T m k f) (hfr : CoreArithmeticNs2054 g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ IsWittSubspaceLePred192 g P T m k f ∧ CoreArithmeticNs2054 g P m k f ∧ (∀ i, Bounded2 g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := mvpoly_poly_exists_lem_66 P f
  choose s hs using fun i => polynomial_rings_exists_of_mvpoly_poly_lem_54 (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, polynomial_rings_prop_lem_1628 (by omega) hb,
    polynomial_rings_prop_lem_1060 (by omega) hfr, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
