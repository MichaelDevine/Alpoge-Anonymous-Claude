import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.MatrixLinear.PolynomialRingsNs1360MatrixEq724

set_option autoImplicit false
namespace PureShimuraBounds.U
open PureShimura

theorem tensorPower : ArtinGaloisNs444 := fun D j => by
  obtain ⟨E, e, h⟩ := PolynomialRingsNs1360.tensorPower D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem matrix_linear_iff_lem_1214 (ch : N.PolynomialRingsMapsNs) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) : IsPolynomialRingsIffPred18 :=
  fun _ _ _ _ C h => PolynomialRingsNs1360.matrix_linear_iff_lem_1214 ch cn lv dvd_rfl base polynomial_rings_eq_lem_776 dq three_pos C h

end PureShimuraBounds.U
