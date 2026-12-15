module
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62PolynomialRingsEq
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsNe
public import Proofs.AbelianHeights.ConvexMeasureNs62DetNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem zmod_eq_lem_1028 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := abelian_heights_ne_zero_lem_322 f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have diff_det_eq_of_matrix_lem_6 : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_ne_zero_lem_92 f _ _) (det_ne_zero_lem_92 f _ _)
  refine zmod_eq_of_matrix_det_lem_12 (by omega) hj0 hj1 (det_ne_zero_lem_92 f _ _) diff_det_eq_of_matrix_lem_6 fun v _ => ?_
  have h1 := f.core_arithmetic_eq_lem_24108 (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.core_arithmetic_eq_lem_24108 t a 0 v, f.core_arithmetic_eq_lem_24108 s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.prop_fld_1828, f.prop_fld_1828] at h2
  exact h2.symm

end Corollaries.ConvexMeasureNs62
