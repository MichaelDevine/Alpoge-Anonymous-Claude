module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem coeff_eq_of_prime_lem_26 (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ) (l : ι) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z)
      ((threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0) = (z l : MatrixLinearNs370.AlgClosureLoc6 p) := by
  have hu : (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 (fun _ : ι => n)) := by
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans (map_intCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) (z l))

theorem witt_subspace_eq_lem_2646 : IsMvpolyPolyPrimeNeZeroPred10 := by
  intro p _ n r H F x y hn hxy
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  rw [map_pow, map_mul, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    coeff_eq_of_prime_lem_26 p n hn, coeff_eq_of_prime_lem_26 p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (mvpolyPolyPrimeDef_20 r F x y (Sum.inl 0) : MatrixLinearNs370.AlgClosureLoc6 p) * (mvpolyPolyPrimeDef_20 r F x y (Sum.inl 1) : MatrixLinearNs370.AlgClosureLoc6 p) =
      ((x * y : ℤ) : MatrixLinearNs370.AlgClosureLoc6 p) := by
    simp [mvpolyPolyPrimeDef_20]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p (x * y)).1 h0)

end Arithmetic2.Roth
