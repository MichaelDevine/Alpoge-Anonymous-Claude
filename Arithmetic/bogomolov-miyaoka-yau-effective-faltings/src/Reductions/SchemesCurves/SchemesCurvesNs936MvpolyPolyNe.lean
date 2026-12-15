import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def IsMvpolyPolyNeZeroPred22 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    D.toScheme ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
  AffineSpace.homOfVector
    (D.ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
        (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
        i.down)

theorem scheme_eq_lem_292 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    IsMvpolyPolyNeZeroPred22 k M n q F D =
      AffineSpace.homOfVector
        (D.ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
        (fun i =>
          Sum.elim
            (fun a : Fin M =>
              (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
                (AffineSpace.coord (Spec (CommRingCat.of k))
                  (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
            (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
            i.down) :=
  rfl

theorem schemes_curves_eq_lem_3572 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    IsMvpolyPolyNeZeroPred22 k M n q F D ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin q)) =
      D.ι ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
  simp [IsMvpolyPolyNeZeroPred22]

theorem scheme_eq_lem_192 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (a : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (IsMvpolyPolyNeZeroPred22 k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))) := by
  simp [IsMvpolyPolyNeZeroPred22]

theorem scheme_eq_lem_240 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (j : Fin q) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (IsMvpolyPolyNeZeroPred22 k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j) := by
  simp [IsMvpolyPolyNeZeroPred22]

def ClosedSchemeStruct12 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (mvpolyPolyIdealDef_20 : X ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth polynomial_rings_eq_lem_1446]
    [LocallyOfFiniteType polynomial_rings_eq_lem_1446] [QuasiCompact polynomial_rings_eq_lem_1446]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ polynomial_rings_eq_lem_1446 = mvpolyPolyIdealDef_20 →
    ∀ (M : ℕ) (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) = polynomial_rings_eq_lem_1446 →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ mvpolyPolyIdealDef_20 = polynomial_rings_eq_lem_6492 →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_step_hyp_15860 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_step_hyp_15860 ∧ LocallyOfFiniteType h_step_hyp_15860 ∧ QuasiCompact h_step_hyp_15860 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ polynomial_rings_eq_lem_1446 = h_step_hyp_15860 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ (n q : ℕ), n = q + r ∧
              ∃ σ : A' ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n)),
                IsClosedImmersion σ ∧
                σ ≫ schemesCurvesDef_216 k M n = g ≫ ρ ∧
                ∃ (F : Fin q →
                    ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤)))
                  (Δ : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤))),
                  RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop σ)) =
                      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k M n)))
                        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
                      Ideal.span (Set.range F) ∧
                  σ ⁻¹ᵁ ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤ ∧
                  Smooth (IsMvpolyPolyNeZeroPred22 k M n q F
                    ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))

end SchemesCurvesNs936

end
