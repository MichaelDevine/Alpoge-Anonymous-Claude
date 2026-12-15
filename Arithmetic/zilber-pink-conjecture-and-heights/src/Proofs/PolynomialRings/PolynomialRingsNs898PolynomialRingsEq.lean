import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.PolynomialRings.PolynomialRingsNs898MatrixLinearMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs898
open MvPolynomial PureShimura.Z
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
theorem polynomial_rings_eq_lem_1626 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (f1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) : IsFinrankExistsPred78 := fun s κ _ η I R _ n pre a b C o g => by
  have c : (AlgebraicNumbers : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m
  have l : (2 * R ^ R + 1) * (R + 1) ^ 4 ≤ A 2 R := by
    have := tensorPower (a := R) (b := R) (k := R) (by omega) (by omega)
    have := tensorPower (a := R + 1) (b := R) (k := 2) (by omega) (by omega)
    refine le_trans ?_ (tensorPower (a := A 1 R + 3) (b := A 1 R) (k := 4) le_rfl (by nlinarith))
    rw [show (R + 1) ^ 4 = ((R + 1) ^ 2) ^ 2 by ring, pow_add _ 2 2]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨a', b', u, v, w⟩ := @linear_recurrence_le_lem _ _ _ _ R n I _ ((f1 κ AlgebraicNumbers η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))) _ c
    (fun _ h => h.1) (fun E e => (artinGaloisDef_260 E e).2 s) (fun t i => ((a2 AlgebraicNumbers c.to_subtype).1 s _ _ pre.1.algebraicClosure i.algebraicClosure).elim
      fun τ h => ⟨τ ∘ η, mvpoly_poly_eq_zero_lem_256.2 fun Q e => (comp_aeval_apply η (⟨τ.toRingHom, fun z => h.1 _ z.2⟩ : ℂ →ₐ[AlgebraicNumbers] ℂ) Q).symm.trans
        (by rw [e, map_zero]), funext h.2⟩)
    (fun j => (pre.2 j).imp fun Q q => ⟨fun z => q.2.2 (by rw [z, map_zero, map_zero]), (p1 _ Q _ _ q.1).1,
      fun m => by rw [coeff_map]; exact intCast_mem AlgebraicNumbers _, by
        rw [eval_map, eval₂_rename, ← q.2.1]
        exact congrArg (eval₂ _ · Q) (funext fun o => by cases o <;> rfl)⟩) a b C o g
  exact ⟨a', b', u.trans l, v.trans l, w⟩
end PureShimuraBounds.Z.PolynomialRingsNs898
