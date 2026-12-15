module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def MatrixLinearNs2248.submoduleDef_34 (C : MatrixLinearNs2248 ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → matrixLinearDef_856 ι B) where
  carrier := {v | ∀ l, ConvexMeasureConeNs26 J (v l) ∧ IsSuppCoeffSumMemPred (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} core_arithmetic_eq_lem_15176 hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (core_arithmetic_eq_lem_15176 l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (core_arithmetic_eq_lem_15176 l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v core_arithmetic_eq_lem_15176 l := by
    constructor
    · intro a ha i hi
      exact (core_arithmetic_eq_lem_15176 l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (core_arithmetic_eq_lem_15176 l).2 a (Finsupp.support_smul ha)

abbrev MatrixLinearNs2248.MatrixLinearStruct270 (C : MatrixLinearNs2248 ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.submoduleDef_34 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (mvpolyPolyDef_992 ι B))).restrictScalars B)
    (C.submoduleDef_34 1 J d)).comap (C.submoduleDef_34 0 J d).subtype

def InjStruct26 : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def MvpolyPolyIdealStruct22 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.MatrixLinearStruct270 J d)

def CardStruct76 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.IsMatrixLinearExistsPred28 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.MatrixLinearStruct270 J m)) →
    Module.Flat B (C.IsMatrixLinearIffPred80 m)

def IsMatrixLinearEqPred1410 : Prop := InjStruct26.{u} → CardStruct76.{u}

def MvpolyPolyIdealStruct132 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.IsMatrixLinearIffPred80 d)

end Arithmetic2.AbelianHeights.MatrixLinearNs8
