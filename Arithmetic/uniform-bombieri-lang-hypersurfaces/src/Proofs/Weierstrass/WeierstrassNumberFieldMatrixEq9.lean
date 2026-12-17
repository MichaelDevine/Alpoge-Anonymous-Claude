module
public import Proofs.NumberField.NumberFieldMatrixDetEq16
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero4

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem ring_hom_zmod_eq_of_alg_hom_lem_2 (f : Frame W p L) (hj : aux_sym_4971 W ≠ 0) (hj' : aux_sym_4971 W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := ne_zero_of_ring_hom_lem_14 f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have aux_sym_6395 : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_ne_zero_of_ring_hom_alg_hom_lem f _ _) (det_ne_zero_of_ring_hom_alg_hom_lem f _ _)
  refine zmod_eq_of_matrix_det_lem_3 (by omega) hj0 hj1 (det_ne_zero_of_ring_hom_alg_hom_lem f _ _) aux_sym_6395 fun v _ => ?_
  have h1 := f.aux_sym_10310 (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.aux_sym_10310 t a 0 v, f.aux_sym_10310 s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.fld_2317, f.fld_2317] at h2
  exact h2.symm

end AuxNs3019.AuxNs273
