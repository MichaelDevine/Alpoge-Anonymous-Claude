module
public import Proofs.WittSubspace.VAbelianHeights36
public import Proofs.LinearRecurrence.LinearRecurrenceNs120LinearRecurrenceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs60
open Polynomial Arithmetic2.V

variable {π S : Type} [Field S] {s : ℕ}

def spec (p : π → S) : MvPolynomial (π ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) S :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => MvPolynomial.C (p k)) MvPolynomial.X)

theorem mvpoly_poly_eq_lem_1788 (p : π → S) {K : Type} [Field K] (ψ : MvPolynomial (Fin s) S →+* K) (θ : K)
    (a : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    mvpolyPolyDef_1352 (fun k => ψ (MvPolynomial.C (p k))) (fun i => ψ (MvPolynomial.X i)) θ a = (a.map (spec p)).eval₂ ψ θ := by
  rw [eval₂_map]
  unfold mvpolyPolyDef_1352
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [abelianHeightsDef_36]
  · cases i <;> simp [abelianHeightsDef_36, spec]

theorem NatDegMvpolyPolyStruct (p : π → S) {W f : (MvPolynomial (π ⊕ Fin s) ℤ)[X]} (hW : W.Monic) :
    (∀ (K : Type) [Field K] [Algebra S K] (t : Fin s → K) (θ : K),
      mvpolyPolyDef_1352 (algebraMap S K ∘ p) t θ W = 0 → mvpolyPolyDef_1352 (algebraMap S K ∘ p) t θ f = 0) ↔
    (f ^ W.natDegree %ₘ W).map (spec p) = 0 := by
  have h_step_hyp_59764 : (W.map (spec p)).Monic := hW.map _
  have IsPolyCoeffNatDegLePred6 : (W.map (spec (s := s) p)).natDegree = W.natDegree := hW.natDegree_map _
  constructor
  · intro hf
    rw [map_modByMonic _ hW, Polynomial.map_pow, ← IsPolyCoeffNatDegLePred6]
    refine LinearRecurrenceNs120.nat_deg_eq_zero_lem_4 h_step_hyp_59764 fun K _ _ θ hθ => ?_
    let _ : Algebra S K := ((algebraMap (MvPolynomial (Fin s) S) K).comp MvPolynomial.C).toAlgebra
    have h := hf K (fun i => algebraMap (MvPolynomial (Fin s) S) K (MvPolynomial.X i)) θ
    have e := mvpoly_poly_eq_lem_1788 p (algebraMap (MvPolynomial (Fin s) S) K) θ
    simp only [Function.comp_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply] at h
    rw [e, e] at h
    exact h hθ
  · intro hF K _ _ t θ hθ
    set ψ : MvPolynomial (Fin s) S →+* K := MvPolynomial.eval₂Hom (algebraMap S K) t
    have e := mvpoly_poly_eq_lem_1788 p ψ θ
    have hc : (fun k => ψ (MvPolynomial.C (p k))) = algebraMap S K ∘ p := by
      funext k; simp [ψ]
    have ht : (fun i => ψ (MvPolynomial.X i)) = t := by
      funext i; simp [ψ]
    rw [hc, ht] at e
    rw [e] at hθ ⊢
    have hsplit := modByMonic_add_div (f ^ W.natDegree) W
    have h2 := congrArg (fun q => (q.map (spec p)).eval₂ ψ θ) hsplit
    simp only [Polynomial.map_add, hF, Polynomial.map_mul, Polynomial.map_pow, eval₂_mul, eval₂_pow,
      hθ, zero_mul, zero_add] at h2
    exact pow_eq_zero_iff'.mp h2.symm |>.1

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs60
