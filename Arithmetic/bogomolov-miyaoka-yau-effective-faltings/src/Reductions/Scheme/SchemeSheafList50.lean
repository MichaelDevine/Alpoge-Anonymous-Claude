import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeDef_284 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p],
    ∃ (n : ℕ) (e : Y ⟶ schemeDef_223 k (ULift.{u} (Fin n))),
      AlgebraicGeometry.IsClosedImmersion e ∧ AuxNs2963 e.ker ∧
        e ≫ schemeDef_189 k (ULift.{u} (Fin n)) = p

def sheafListDef_8 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AuxNs918 (schemeDef_189 k (ULift.{u} (Fin n)))
      ([] : List (schemeDef_223 k (ULift.{u} (Fin n))).IdealSheafData)

def auxDef_9415 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u} (Fin n)))

def schemeDef_123 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] (n m : ℕ)
    (e₁ : Y ⟶ schemeDef_223 k (ULift.{u} (Fin n)))
    [AlgebraicGeometry.IsClosedImmersion e₁]
    (e₂ : Y ⟶ schemeDef_223 k (ULift.{u} (Fin m)))
    [AlgebraicGeometry.IsClosedImmersion e₂],
    e₁ ≫ schemeDef_189 k (ULift.{u} (Fin n)) = p →
    e₂ ≫ schemeDef_189 k (ULift.{u} (Fin m)) = p →
    ∃ Φ : schemeDef_223 k (ULift.{u} (Fin n ⊕ Fin m)) ≅
            schemeDef_223 k (ULift.{u} (Fin n ⊕ Fin m)),
      Φ.hom ≫ schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) =
          schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) ∧
        AffineSpace.homOfVector p (schemeDef_96 n m e₁) ≫ Φ.hom =
          AffineSpace.homOfVector p (schemeDef_7 n m e₂)

abbrev AuxNs2866 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AuxStruct71 Y

def schemeDef_291 (R : AuxNs2866.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_1632] [AlgebraicGeometry.QuasiCompact aux_sym_1632]
    [AlgebraicGeometry.IsReduced V] [AlgebraicGeometry.IsAffine V]
    (φ : V ⟶ Y) [AlgebraicGeometry.IsOpenImmersion φ],
    φ ≫ aux_sym_9633 = aux_sym_1632 → AuxNs3978 φ (R k V aux_sym_1632) (R k Y aux_sym_9633)

def schemeDef_118 (R : AuxNs2866.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y W : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) (aux_sym_5994 : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_5994] [AlgebraicGeometry.QuasiCompact aux_sym_5994]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ aux_sym_9633 = aux_sym_5994 → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) →
    AuxNs1146 φ (R k W aux_sym_5994) (R k Y aux_sym_9633)

def schemeDef_259 (R : AuxNs2866.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (aux_sym_125 p K)]
    [AlgebraicGeometry.IsAffine (aux_sym_125 p K)],
    AuxNs1146 (schemeDef_148 p K)
      (R K (aux_sym_125 p K) (schemeDef_229 p K)) (R k Y p)

def schemeDef_54 (R : AuxNs2866.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (B : AuxStruct71 Y) : Prop :=
  ∀ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ p = q → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) → AuxNs1146 φ (R k W q) B

def schemeDef_220 (R : AuxNs2866.{u}) : Prop :=
  schemeDef_118 R →
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
    ∃ B : AuxStruct71 Y, (∀ i, i < B.length → B.center i ≠ ⊤) ∧ schemeDef_54 R k Y p B

def schemeDef_33 (R : AuxNs2866.{u}) : Prop :=
  schemeDef_291 R → schemeDef_259 R →
  ∀ F : schemeDef_214.{u},
    (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
      [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
      schemeDef_54 R k X f (F k X f)) →
    schemeDef_243 F

end AuxNs6572
