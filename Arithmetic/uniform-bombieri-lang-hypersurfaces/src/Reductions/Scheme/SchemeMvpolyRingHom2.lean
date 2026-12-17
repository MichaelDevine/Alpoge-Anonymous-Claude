import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeMvpolyIdeal2
import Reductions.Scheme.SchemeMvpolyRingHom
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def mvpolyRingHomDef_13 (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem mvpoly_eq_lem_52 (k : Type u) [Field k] (M n : ℕ) (c : k) :
    mvpolyRingHomDef_13 k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvpolyRingHomDef_13]

theorem mvpoly_lem_215 (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    mvpolyRingHomDef_13 k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [mvpolyRingHomDef_13]

private theorem mvpoly_eq_zero_lem_39 (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem mvpoly_eq_zero_lem_57 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (mvpolyRingHomDef_13 k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [mvpoly_eq_lem_52]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, mvpoly_lem_215, MvPolynomial.pderiv_mul, hq, mvpoly_eq_zero_lem_39]
    simp

private theorem of_scheme_lem_518 (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (schemeDef_57 k M n).appTop ((schemeDef_189 k (ULift.{u} (Fin M))).appTop y) =
      (schemeDef_189 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((schemeDef_57 k M n) ≫ schemeDef_189 k (ULift.{u} (Fin M))).appTop y
      = (schemeDef_189 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [aux_lem_33539]
  exact h2

private theorem mvpoly_lem_262 (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (schemeDef_57 k M n).appTop (mvpolyRingHomDef_12 k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [scheme_mvpoly_lem_7, scheme_mvpoly_lem_7, of_scheme_lem_518]

private theorem mvpoly_lem_8 (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (schemeDef_57 k M n).appTop (mvpolyRingHomDef_12 k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem of_mvpoly_lem_14 (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((schemeDef_57 k M n).appTop (mvpolyRingHomDef_12 k (ULift.{u} (Fin M)) p)) =
      mvpolyRingHomDef_13 k M n p := by
  have key :
      ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((schemeDef_57 k M n).appTop).hom).comp
            ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M))).toRingHom))
        = mvpolyRingHomDef_13 k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((schemeDef_57 k M n).appTop
            (mvpolyRingHomDef_12 k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = mvpolyRingHomDef_13 k M n (MvPolynomial.C c)
      rw [mvpoly_lem_262, RingEquiv.symm_apply_apply, mvpoly_eq_lem_52]
    · intro a
      show (mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((schemeDef_57 k M n).appTop
            (mvpolyRingHomDef_12 k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = mvpolyRingHomDef_13 k M n (MvPolynomial.X a)
      rw [mvpoly_lem_8, RingEquiv.symm_apply_apply]
      simp [mvpolyRingHomDef_13]
  exact RingHom.congr_fun key p

theorem mvpoly_eval_lem_23 (k : Type u) [Field k] (M n : ℕ) :
    ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (auxDef_2944 k M n) =
      MvPolynomial.eval₂Hom
        ((mvpolyRingHomDef_13 k M n).comp ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := of_mvpoly_lem_14 k M n
      ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem mvpoly_eval_lem_6 (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
    (mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm (auxDef_2944 k M n p) =
      MvPolynomial.eval₂
        ((mvpolyRingHomDef_13 k M n).comp ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (mvpoly_eval_lem_23 k M n) p

private theorem mvpoly_eval_of_ring_hom_lem_6 (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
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

theorem mvpoly_lem_278 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(schemeDef_223 k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm (auxDef_2944 k M n p)) =
      (mvpolyRingHomDef_12 k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (auxDef_2944 k M n (MvPolynomial.pderiv i p)) := by
  rw [mvpoly_eval_lem_6, mvpoly_eval_lem_6]
  refine mvpoly_eval_of_ring_hom_lem_6 k M n
    ((mvpolyRingHomDef_13 k M n).comp ((mvpolyRingHomDef_12 k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact mvpoly_eq_zero_lem_57 k M n i _

end AuxNs6572

end
