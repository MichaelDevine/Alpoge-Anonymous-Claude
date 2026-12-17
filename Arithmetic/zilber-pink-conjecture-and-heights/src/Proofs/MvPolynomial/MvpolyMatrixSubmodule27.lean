module
public import Proofs.Finset.FinsetCardCoeff
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def AuxNs5437.submoduleFinsetFinsuppDef (C : AuxNs5437 ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → auxDef_7772 ι B) where
  carrier := {v | ∀ l, AuxNs6681 J (v l) ∧ coeffSumDef_3 (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} aux_sym_6589 hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (aux_sym_6589 l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (aux_sym_6589 l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v aux_sym_6589 l := by
    constructor
    · intro a ha i hi
      exact (aux_sym_6589 l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (aux_sym_6589 l).2 a (Finsupp.support_smul ha)

abbrev AuxNs5437.matrixSubmoduleFinsetDef_2 (C : AuxNs5437 ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.submoduleFinsetFinsuppDef 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (mvpolyRingHomDef_11 ι B))).restrictScalars B)
    (C.submoduleFinsetFinsuppDef 1 J d)).comap (C.submoduleFinsetFinsuppDef 0 J d).subtype

def linearMapDef_32 : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def mvpolyMatrixIdealDef_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : AuxNs5437 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.matrixSubmoduleFinsetDef_2 J d)

def finsetCardDef_42 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.finsetDef_41 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.matrixSubmoduleFinsetDef_2 J m)) →
    Module.Flat B (C.aux_sym_6678 m)

def auxDef_10165 : Prop := linearMapDef_32.{u} → finsetCardDef_42.{u}

def mvpolyMatrixIdealDef_8 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.aux_sym_6678 d)

end aux_sym_5167.aux_sym_6953.AuxNs41
