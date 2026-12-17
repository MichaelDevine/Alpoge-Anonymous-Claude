import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

abbrev schemeDef_223 (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev schemeDef_189 (k : Type u) [Field k] (n : Type u) :
    schemeDef_223 k n ⟶ Spec (CommRingCat.of k) :=
  schemeDef_223 k n ↘ Spec (CommRingCat.of k)

def schemeDef_93 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ schemeDef_223 k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem scheme_eq_lem_77 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ schemeDef_223 k n) (i : n) :
    schemeDef_93 f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def schemeDef_96 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_223 k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => schemeDef_93 f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem eq_of_scheme_lem_441 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_223 k (ULift.{u} (Fin n))) (a : Fin n) :
    schemeDef_96 n m f (ULift.up (Sum.inl a)) = schemeDef_93 f (ULift.up a) := rfl

@[simp]
theorem eq_zero_of_scheme_lem_5 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_223 k (ULift.{u} (Fin n))) (b : Fin m) :
    schemeDef_96 n m f (ULift.up (Sum.inr b)) = 0 := rfl

def schemeDef_7 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_223 k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => schemeDef_93 f (ULift.up b)) i.down

@[simp]
theorem eq_zero_of_scheme_lem_17 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_223 k (ULift.{u} (Fin m))) (a : Fin n) :
    schemeDef_7 n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem eq_of_scheme_lem_515 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ schemeDef_223 k (ULift.{u} (Fin m))) (b : Fin m) :
    schemeDef_7 n m f (ULift.up (Sum.inr b)) = schemeDef_93 f (ULift.up b) := rfl

end AuxNs6572
