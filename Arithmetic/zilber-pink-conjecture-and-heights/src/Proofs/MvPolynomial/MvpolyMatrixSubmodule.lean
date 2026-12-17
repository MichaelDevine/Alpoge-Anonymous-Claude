module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule27
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial TensorProduct AuxNs5437

section algHomDef_75

variable {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M] [Module B M]

def aux_sym_6721 (y : C → Module.End B M) (N : ℕ) (c : Finset C → M) (J : Finset C) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (y j ^ N) (c (J.erase j))

def finsetProdDef_20 (y : C → Module.End B M) (I : Finset C) : Module.End B M :=
  ((I.sort (· ≤ ·)).map y).prod

def AuxNs5088 (y : C → Module.End B M) (ℳ : ℕ → Submodule B M) (q m : ℕ) : Prop :=
  ∀ (N : ℕ) (c : Finset C → M), (∀ I, I.card = q → c I ∈ ℳ (m + q * N)) →
    (∀ J, J.card = q + 1 → ∃ N', (finsetProdDef_20 y J ^ N') (aux_sym_6721 y N c J) = 0) →
    ∃ (N' : ℕ) (b : Finset C → M), (∀ I, I.card + 1 = q → b I ∈ ℳ (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (finsetProdDef_20 y I ^ N') (c I) = aux_sym_6721 y (N + N') b I

end algHomDef_75

def mvpolyLinearMapIdealDef {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (c : C) : Module.End B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  (LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).rTensor P

def mvpolySubmoduleLinearMapDef {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (m : ℕ) : Submodule B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  LinearMap.range (((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
    (homogeneousSubmodule C B m).subtype).rTensor P)

def mvpolyIdealLocalizationDef_6 : Prop :=
  ∀ (B C : Type) [CommRing B] [IsNoetherianRing B] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C B)), (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₀ : ℕ, ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      AuxNs5088 (mvpolyLinearMapIdealDef 𝔞 (ν →₀ B')) (mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B')) q m

def mvpolyMatrixIdealDef_11 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    ∃ C : AuxNs5437 ι B, C.rank 0 = 1 ∧ (∀ k, C.twist 0 k = 0) ∧
      (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) ∧
      ∀ j d₀, C.matrixDef_97 j d₀

def auxDef_5652 : Prop := mvpolyMatrixDef_23.{u} → mvpolyMatrixIdealDef_11.{u}

def mvpolyMatrixIdealDef_12 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] (φ : B →+* B') (C : AuxNs5437 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ v : Fin (C.rank 0) → MvPolynomial ι B',
      (∃ u, ((C.aux_sym_125 φ).diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞.map (MvPolynomial.map φ)

def mvpolyMatrixLinearMapDef : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : AuxNs5437 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), C.rank 0 = 1 → (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ q m : ℕ, C.finsetDef_41 0 q m →
      AuxNs5088 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c)))
        (fun m => LinearMap.range ((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B m).subtype)) q m

def mvpolyLinearMapIdealDef_3 : Prop :=
  ∀ (ι B B' ν : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    AuxNs5088 (fun c => LinearMap.mulLeft B'
        (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (X c)))
      (fun m => LinearMap.range
        ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B' m).subtype)) q m →
    AuxNs5088 (mvpolyLinearMapIdealDef 𝔞 (ν →₀ B')) (mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B')) q m

def mvpolyIdealDef_48 : Prop :=
  ∀ (ι B B' ν : Type u) [LinearOrder ι] [IsEmpty ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ), 1 ≤ m →
    AuxNs5088 (mvpolyLinearMapIdealDef 𝔞 (ν →₀ B')) (mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B')) q m

end aux_sym_5167.aux_sym_6953.AuxNs41
