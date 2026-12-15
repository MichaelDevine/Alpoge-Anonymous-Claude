import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

abbrev schemeDef_222 (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev schemesCurvesDef_584 (k : Type u) [Field k] (n : Type u) :
    schemeDef_222 k n ⟶ Spec (CommRingCat.of k) :=
  schemeDef_222 k n ↘ Spec (CommRingCat.of k)

def schemeDef_82 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ schemeDef_222 k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_966 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ schemeDef_222 k n) (i : n) :
    schemeDef_82 f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def schemeDef_86 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_222 k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => schemeDef_82 f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem schemes_curves_eq_of_scheme_lem_978 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_222 k (ULift.{u} (Fin n))) (a : Fin n) :
    schemeDef_86 n m f (ULift.up (Sum.inl a)) = schemeDef_82 f (ULift.up a) := rfl

@[simp]
theorem schemes_curves_eq_zero_of_scheme_lem_4 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_222 k (ULift.{u} (Fin n))) (b : Fin m) :
    schemeDef_86 n m f (ULift.up (Sum.inr b)) = 0 := rfl

def schemeDef_6 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_222 k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => schemeDef_82 f (ULift.up b)) i.down

@[simp]
theorem schemes_curves_eq_zero_of_scheme_lem_24 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_222 k (ULift.{u} (Fin m))) (a : Fin n) :
    schemeDef_6 n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_1146 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_222 k (ULift.{u} (Fin m))) (b : Fin m) :
    schemeDef_6 n m f (ULift.up (Sum.inr b)) = schemeDef_82 f (ULift.up b) := rfl

end SchemesCurvesNs936
