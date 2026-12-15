import Proofs.PolynomialRings.PolynomialRingsNs190PolynomialRingsNorm
import Proofs.PolynomialRings.PolynomialRingsNs190MvpolyPolyNorm
import Proofs.PolynomialRings.PolynomialRingsNs190Chart

noncomputable section

open Set

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Hyperbolic (Space2)

open PolynomialRingsNs190 in
theorem polynomial_rings_eq_lem_3298 : IsLinearRecurrenceEqPred136 := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 l hU hE
  have hΔ : ∀ ξ : Space2 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (ArtinGaloisStruct12 ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.abs_le_lem_6 (ArtinGaloisStruct12 ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, mvpoly_poly_eq_lem_2110, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : IsMvpolyPolySeparableNeZeroPred U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : Space2 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    (sum_ne_zero_lem_4 hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [linear_recurrence_eq_lem_70]; exact ⟨core_arithmetic_eq_lem_15176, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs116.polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hU.1
    obtain ⟨t, ht⟩ := ht v core_arithmetic_eq_lem_15176
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨mvpolyPolyAbsDef_24 U u _, ⟨hU, polynomial_rings_eq_lem_1644 l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, polynomial_rings_eq_of_mvpoly_poly_lem_760 hk (polynomial_rings_eq_lem_4700 l hk hU hu' hs h₀) fun p =>
      mvpoly_poly_eq_lem_606 (hu p) (polynomial_rings_eq_lem_4050 l hk hU hu' hs h₀ (hu' p)), fun f hf => polynomial_rings_eq_lem_4050 l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (linear_recurrence_eq_lem_70 _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 ht

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
