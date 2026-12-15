module

public import Proofs.MatrixLinear.MatrixLinearNs24TensorLiouvilleNs20

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

private noncomputable def mvpolyPolyMvpolyDef_138 {σ T : Type} [CommRing T] (P : MvPolynomial σ T)
    (a : σ → T) : MvPolynomial Unit (MvPolynomial σ T) :=
  eval₂ (C.comp C) (fun i => C (X i) + X () * C (C (a i))) P

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_186 {σ T S : Type} [CommRing T] [CommRing S] (P : MvPolynomial σ T)
    (a : σ → T) (φ : MvPolynomial Unit (MvPolynomial σ T) →+* S) :
    φ (mvpolyPolyMvpolyDef_138 P a) =
      eval₂ ((φ.comp C).comp C) (fun i => φ (C (X i)) + φ (X ()) * φ (C (C (a i)))) P := by
  rw [mvpolyPolyMvpolyDef_138, eval₂_comp_left]
  congr 1
  funext i
  simp

theorem polynomial_rings_eq_lem_4974 : ComplexAnalyticNs98 := by
  intro h_eq_hyp_9734 k T σ _ _ _ _ P a hP S _ x t z
  have key : mvpolyPolyMvpolyDef_138 P a = C P := by
    refine h_eq_hyp_9734 k (MvPolynomial σ T) Unit _ _ fun w => ?_
    have hC : (eval fun i => algebraMap k (MvPolynomial σ T) (w i)).comp C = RingHom.id _ :=
      RingHom.ext fun _ => eval_C _
    have hw := hP (w ())
    rw [aeval_def, algebraMap_eq] at hw
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_186, eval_C, hC, RingHom.id_comp]
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_apply] using hw
  have h := congrArg (eval₂Hom (eval₂Hom x t) fun _ => z) key
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_186] at h
  simpa using h

end Arithmetic2.AbelianHeights.MatrixLinearNs24
