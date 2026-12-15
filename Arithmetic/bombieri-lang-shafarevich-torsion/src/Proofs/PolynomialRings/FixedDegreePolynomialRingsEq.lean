import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs830

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = abelianHeightsDef_36 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, abelianHeightsDef_36]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [abelianHeightsDef_36]

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end PolynomialRingsNs830

open PolynomialRingsNs830 in
theorem polynomial_rings_eq_lem_3760 : PolynomialRingsNs830 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [primePrimeDef, Option.elim]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1238]
    exact h_le_hyp_8720.zero i
  · simp only [primePrimeDef, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixMatrixDef_194]
      field_simp [h_le_hyp_8720.ne_zero l]
    simp_rw [hcol, deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_1238, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_le_hyp_8720.tangent b i
    calc ∑ l, abelianHeightsDef_36 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, abelianHeightsDef_36 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end Arithmetic2.FixedDegree
