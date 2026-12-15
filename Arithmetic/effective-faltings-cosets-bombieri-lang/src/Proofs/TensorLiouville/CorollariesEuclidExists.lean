module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Module Polynomial

def IsEuclidExistsPred (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def FinrankStruct80 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → IsSeparableExistsPred6 F

def IsTensorLiouvilleExistsPred24 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def IsSeparableNatDegExistsPred4 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → IsPrimeDvdPred22 (f.eval (i : ℤ))

def IsNatDegExistsPred8 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def IsMvpolyPolyEuclidExistsPred : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def IsEuclidEqPred2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → ¬ Dense S

def IsTensorLiouvilleEqPred34 : Prop := IsSeparableExistsPred14 → IsTensorLiouvilleExistsPred24

def IsTensorLiouvilleEqPred46 : Prop := IsSeparableExistsPred14 → IsSeparableNatDegExistsPred4

def IsTensorLiouvilleEqPred74 : Prop := IsSeparableExistsPred14 → IsNatDegExistsPred8

def IsTensorLiouvilleEqPred66 : Prop := FinrankStruct80 → IsMvpolyPolyEuclidExistsPred

def IsTensorLiouvilleEqPred26 : Prop := IsSeparableExistsPred4 → IsMvpolyPolyEuclidExistsPred

def IsTensorLiouvilleEqPred24 : Prop := IsSeparableExistsPred4 → IsEuclidEqPred2

end Corollaries
