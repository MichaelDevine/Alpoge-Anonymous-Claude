module
public import Proofs.MatrixLinear.MatrixLinearNs8Submodule34
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial TensorProduct MatrixLinearNs2248

section IsMatrixLinearExistsPred166

variable {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M] [Module B M]

def IsCardSumLtPred2 (y : C → Module.End B M) (N : ℕ) (c : Finset C → M) (J : Finset C) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (y j ^ N) (c (J.erase j))

def IsSubmoduleLePred14 (y : C → Module.End B M) (I : Finset C) : Module.End B M :=
  ((I.sort (· ≤ ·)).map y).prod

def WittSubspaceVanishingNs2 (y : C → Module.End B M) (ℳ : ℕ → Submodule B M) (q m : ℕ) : Prop :=
  ∀ (N : ℕ) (c : Finset C → M), (∀ I, I.card = q → c I ∈ ℳ (m + q * N)) →
    (∀ J, J.card = q + 1 → ∃ N', (IsSubmoduleLePred14 y J ^ N') (IsCardSumLtPred2 y N c J) = 0) →
    ∃ (N' : ℕ) (b : Finset C → M), (∀ I, I.card + 1 = q → b I ∈ ℳ (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (IsSubmoduleLePred14 y I ^ N') (c I) = IsCardSumLtPred2 y (N + N') b I

end IsMatrixLinearExistsPred166

def mvpolyPolyMvpolyDef_116 {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (c : C) : Module.End B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  (LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).rTensor P

def mvpolyPolySubmoduleDef_4 {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (m : ℕ) : Submodule B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  LinearMap.range (((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
    (homogeneousSubmodule C B m).subtype).rTensor P)

def MvpolyPolyIdealStruct190 : Prop :=
  ∀ (B C : Type) [CommRing B] [IsNoetherianRing B] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C B)), (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₀ : ℕ, ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      WittSubspaceVanishingNs2 (mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B')) (mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B')) q m

def MvpolyPolyIdealStruct176 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    ∃ C : MatrixLinearNs2248 ι B, C.rank 0 = 1 ∧ (∀ k, C.twist 0 k = 0) ∧
      (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) ∧
      ∀ j d₀, C.IsMatrixLinearExistsPred138 j d₀

def IsMatrixLinearEqPred760 : Prop := MvpolyPolyMatrixStruct58.{u} → MvpolyPolyIdealStruct176.{u}

def IsMvpolyPolyIdealIffPred28 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] (φ : B →+* B') (C : MatrixLinearNs2248 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ v : Fin (C.rank 0) → MvPolynomial ι B',
      (∃ u, ((C.injDef φ).diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞.map (MvPolynomial.map φ)

def MvpolyPolyIdealStruct48 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : MatrixLinearNs2248 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), C.rank 0 = 1 → (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ q m : ℕ, C.IsMatrixLinearExistsPred28 0 q m →
      WittSubspaceVanishingNs2 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c)))
        (fun m => LinearMap.range ((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B m).subtype)) q m

def IsMvpolyPolyIdealEqPred16 : Prop :=
  ∀ (ι B B' ν : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    WittSubspaceVanishingNs2 (fun c => LinearMap.mulLeft B'
        (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (X c)))
      (fun m => LinearMap.range
        ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B' m).subtype)) q m →
    WittSubspaceVanishingNs2 (mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B')) (mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B')) q m

def IsMvpolyPolyIdealLePred28 : Prop :=
  ∀ (ι B B' ν : Type u) [LinearOrder ι] [IsEmpty ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ), 1 ≤ m →
    WittSubspaceVanishingNs2 (mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B')) (mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B')) q m

end Arithmetic2.AbelianHeights.MatrixLinearNs8
