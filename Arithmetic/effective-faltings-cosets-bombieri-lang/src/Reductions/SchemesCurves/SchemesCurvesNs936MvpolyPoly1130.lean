import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly306
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly470
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def mvpolyPolyDef_1130 (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem mvpoly_poly_eq_lem_624 (k : Type u) [Field k] (M n : ℕ) (c : k) :
    mvpolyPolyDef_1130 k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvpolyPolyDef_1130]

theorem mvpoly_poly_eq_lem_1812 (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    mvpolyPolyDef_1130 k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [mvpolyPolyDef_1130]

private theorem mvpoly_poly_deriv_eq_zero_lem_20 (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem mvpoly_poly_deriv_eq_zero_lem_32 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (mvpolyPolyDef_1130 k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [mvpoly_poly_eq_lem_624]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, mvpoly_poly_eq_lem_1812, MvPolynomial.pderiv_mul, hq, mvpoly_poly_deriv_eq_zero_lem_20]
    simp

private theorem schemes_curves_eq_lem_4050 (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (schemesCurvesDef_216 k M n).appTop ((schemesCurvesDef_584 k (ULift.{u} (Fin M))).appTop y) =
      (schemesCurvesDef_584 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((schemesCurvesDef_216 k M n) ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M))).appTop y
      = (schemesCurvesDef_584 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [schemes_curves_eq_lem_4108]
  exact h2

private theorem mvpoly_poly_eq_lem_2162 (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (schemesCurvesDef_216 k M n).appTop (mvpolyPolyDef_1104 k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [mvpoly_poly_scheme_eq_lem_10, mvpoly_poly_scheme_eq_lem_10, schemes_curves_eq_lem_4050]

private theorem mvpoly_poly_eq_lem_82 (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (schemesCurvesDef_216 k M n).appTop (mvpolyPolyDef_1104 k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem schemes_curves_eq_of_mvpoly_poly_lem_8 (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((schemesCurvesDef_216 k M n).appTop (mvpolyPolyDef_1104 k (ULift.{u} (Fin M)) p)) =
      mvpolyPolyDef_1130 k M n p := by
  have key :
      ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((schemesCurvesDef_216 k M n).appTop).hom).comp
            ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M))).toRingHom))
        = mvpolyPolyDef_1130 k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((schemesCurvesDef_216 k M n).appTop
            (mvpolyPolyDef_1104 k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = mvpolyPolyDef_1130 k M n (MvPolynomial.C c)
      rw [mvpoly_poly_eq_lem_2162, RingEquiv.symm_apply_apply, mvpoly_poly_eq_lem_624]
    · intro a
      show (mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((schemesCurvesDef_216 k M n).appTop
            (mvpolyPolyDef_1104 k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = mvpolyPolyDef_1130 k M n (MvPolynomial.X a)
      rw [mvpoly_poly_eq_lem_82, RingEquiv.symm_apply_apply]
      simp [mvpolyPolyDef_1130]
  exact RingHom.congr_fun key p

theorem mvpoly_poly_eq_lem_2208 (k : Type u) [Field k] (M n : ℕ) :
    ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (mvpolyPolyDef_306 k M n) =
      MvPolynomial.eval₂Hom
        ((mvpolyPolyDef_1130 k M n).comp ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := schemes_curves_eq_of_mvpoly_poly_lem_8 k M n
      ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem mvpoly_poly_eq_lem_726 (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    (mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm (mvpolyPolyDef_306 k M n p) =
      MvPolynomial.eval₂
        ((mvpolyPolyDef_1130 k M n).comp ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (mvpoly_poly_eq_lem_2208 k M n) p

private theorem mvpoly_poly_deriv_eq_lem_252 (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.eval₂ f
          (fun j : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) p) =
      MvPolynomial.eval₂ f
        (fun j : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)))
        (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i t
    rw [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    exact hf t
  · rename_i q r hq hr
    simp [MvPolynomial.eval₂_add, hq, hr]
  · rename_i q j hq
    have hX : MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) =
        MvPolynomial.eval₂ f
          (fun l : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr l) : ULift.{u} (Fin M ⊕ Fin n)))
          (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases h : i = j
      · subst h
        simp
      · simp [MvPolynomial.pderiv_X, h]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, hq, hX]

theorem mvpoly_poly_deriv_eq_lem_256 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm (mvpolyPolyDef_306 k M n p)) =
      (mvpolyPolyDef_1104 k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (mvpolyPolyDef_306 k M n (MvPolynomial.pderiv i p)) := by
  rw [mvpoly_poly_eq_lem_726, mvpoly_poly_eq_lem_726]
  refine mvpoly_poly_deriv_eq_lem_252 k M n
    ((mvpolyPolyDef_1130 k M n).comp ((mvpolyPolyDef_1104 k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact mvpoly_poly_deriv_eq_zero_lem_32 k M n i _

end SchemesCurvesNs936

end
