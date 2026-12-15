import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsNs1424
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.AbelianHeightsNs124 (coeff_eq_of_mvpoly_poly_lem_12 coeff_prop_of_mvpoly_poly_lem_40)

namespace PolynomialRingsNs2076

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1112 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [abelianHeightsDef_36, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [abelianHeightsDef_36, subst] at hp ⊢ <;> rw [hp]

theorem coeff_sum_le_of_mvpoly_poly_lem_10 {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : IsSumLePred28 G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : Bounded2 N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [coeff_eq_of_mvpoly_poly_lem_12]
  refine hQ N F γ c _ ⟨_, 1, coeff_prop_of_mvpoly_poly_lem_40 hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end PolynomialRingsNs2076

open PolynomialRingsNs2076 in
theorem polynomial_rings_eq_lem_5296 (G : ℕ → ℕ) (hQ : IsSumLePred28 G) : PolynomialRingsNs2076 G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1728.tot_deg_le_of_mvpoly_poly_lem_340 c q).trans hq.1, coeff_sum_le_of_mvpoly_poly_lem_10 hQ c hq, ?_⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1112, h, map_zero]
  · have := polynomial_rings_eq_of_mvpoly_poly_lem_1112 (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
