import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValues
import Proofs.PolynomialRings.PolynomialRingsNs1992SupportedSuppAbsIffPart2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem mvpoly_poly_eq_lem_1426 {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K, G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem polynomial_rings_eq_zero_lem_202 : IsPrimeIrredExistsPred := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : ConvexMeasureNs106 (primeDef_54 r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < primeDef_54 r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : ConvexMeasureNs106 (primeDef_54 r n)) 1) F = 0 := h _ rfl
    rw [← PolynomialRingsNs1992.polynomial_rings_eq_lem_1500 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    PolynomialRingsNs1992.abs_le_of_deriv_supp_lem (deriv_eq_zero_lem_46 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := mvpoly_poly_eq_lem_1426 F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end Arithmetic2.PolynomialRingsNs1992
