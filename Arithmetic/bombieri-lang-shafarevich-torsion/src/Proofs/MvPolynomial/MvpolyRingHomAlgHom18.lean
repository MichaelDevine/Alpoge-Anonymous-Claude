module

public import Proofs.MvPolynomial.MvpolyMatrixDet86

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private noncomputable def mvpolyEvalDef_24 {σ T : Type} [CommRing T] (P : MvPolynomial σ T)
    (a : σ → T) : MvPolynomial Unit (MvPolynomial σ T) :=
  eval₂ (C.comp C) (fun i => C (X i) + X () * C (C (a i))) P

private lemma eval_of_mvpoly_ring_hom_lem_2 {σ T S : Type} [CommRing T] [CommRing S] (P : MvPolynomial σ T)
    (a : σ → T) (φ : MvPolynomial Unit (MvPolynomial σ T) →+* S) :
    φ (mvpolyEvalDef_24 P a) =
      eval₂ ((φ.comp C).comp C) (fun i => φ (C (X i)) + φ (X ()) * φ (C (C (a i)))) P := by
  rw [mvpolyEvalDef_24, eval₂_comp_left]
  congr 1
  funext i
  simp

theorem aux_lem_22321 : AuxNs3688 := by
  intro h_step_55675 k T σ _ _ _ _ P a hP S _ x t z
  have key : mvpolyEvalDef_24 P a = C P := by
    refine h_step_55675 k (MvPolynomial σ T) Unit _ _ fun w => ?_
    have hC : (eval fun i => algebraMap k (MvPolynomial σ T) (w i)).comp C = RingHom.id _ :=
      RingHom.ext fun _ => eval_C _
    have hw := hP (w ())
    rw [aeval_def, algebraMap_eq] at hw
    rw [eval_of_mvpoly_ring_hom_lem_2, eval_C, hC, RingHom.id_comp]
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_apply] using hw
  have h := congrArg (eval₂Hom (eval₂Hom x t) fun _ => z) key
  rw [eval_of_mvpoly_ring_hom_lem_2] at h
  simpa using h

end aux_sym_5167.aux_sym_6953.AuxNs60
