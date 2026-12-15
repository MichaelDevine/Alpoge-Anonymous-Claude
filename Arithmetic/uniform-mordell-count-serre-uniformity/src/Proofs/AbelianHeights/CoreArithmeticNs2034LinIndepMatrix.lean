module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034

open AbcStatement Real Module Matrix Complex
open scoped Classical

def IsLinIndepMatrixNcardExistsPred (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
    p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
    LinearIndependent ℂ fun i m => sumZmodDef_8 Λ (S i m)

def AbelianHeightsNs574 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def AbelianHeightsNs564 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)), ArtinGaloisNs2306 Λ → 0 ∉ s →
    ∑ a ∈ s, ‖6 * Λ.weierstrassP (polynomialRingsDef_88 Λ a) ^ 2 - Λ.g₂ / 2‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4

def IsAbelianHeightsEqPred12 : Prop := AbelianHeightsNs540 → AbelianHeightsNs574 → AbelianHeightsNs564

def MatrixLinearNs1760 : Prop :=
  ∀ (ι X : Type) [Fintype ι] (F : ι → X → ℂ) (x : ι → X), ∃ s : Finset ι,
    LinearIndependent ℂ (fun i : s => F i) ∧
      ‖∑ i, F i (x i)‖ ^ 2 ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2

def IsAbelianHeightsEqPred1086 : Prop := TensorLiouvilleNs20 → MatrixLinearNs1760

def AbelianHeightsNs402 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (ι : Type) [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (δ : ℂ),
    ArtinGaloisNs2306 Λ → (∀ i m, 0 ∉ S i m) → (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
    (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) → (∀ i, sumZmodDef_8 Λ (S i (x i)) = δ) →
    (p : ℝ) ^ 4 * (180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4) ^ 2 ≤ 10 ^ 4 * Fintype.card ι * A.ncard * ‖δ‖ ^ 2 →
      IsLinIndepMatrixNcardExistsPred p Λ A

def IsZmodEqPred24 : Prop := MatrixLinearNs1760 → AbelianHeightsNs564 → AbelianHeightsNs402

def zmodDef_12 (p : ℕ) : Fin 2 → ZMod p := Pi.single 0 1

def IsZmodZmodExistsPred2 {p : ℕ} [NeZero p] (u ν : Fin 2 → ZMod p) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => ∃ t : ZMod p, a = u + t • ν

def CoreArithmeticNs2494 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ZMod p), 3 ≤ p → ν ≠ 0 → (∀ t : ZMod p, zmodDef_12 p ≠ t • ν) →
    ∃ (S : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (IsMatrixAbsZmodExistsPred2 ν).ncard = p ^ 3 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ IsMatrixAbsZmodExistsPred2 ν, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ IsMatrixAbsZmodExistsPred2 ν, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = IsZmodZmodExistsPred2 (zmodDef_12 p) ν

def IsMatrixPrimeNcardExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 3 ≤ p → MatrixLinearNs2686 J →
    ∃ (S : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
      (x : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (IsMatrixAbsZmodExistsPred J).ncard = p ^ 2 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ IsMatrixAbsZmodExistsPred J, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ IsMatrixAbsZmodExistsPred J, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = {zmodDef_12 p}

def AbelianHeightsNs212 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → ArtinGaloisNs2306 Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → IsMatrixAbsZmodExistsPred2 ν = IsMatrixAbsZmodExistsPred2 (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖sumZmodDef_8 Λ (IsZmodZmodExistsPred2 (zmodDef_12 p) ν)‖

def IsAbelianHeightsEqPred308 : Prop := AbelianHeightsNs540 → AbelianHeightsNs574 → AbelianHeightsNs212

def IsPrimeNormLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair), 10 ^ 8 ≤ p → ArtinGaloisNs2306 Λ →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖sumZmodDef_8 Λ {zmodDef_12 p}‖

def IsAbelianHeightsEqPred486 : Prop := AbelianHeightsNs540 → AbelianHeightsNs574 → IsPrimeNormLePred2

def CoreArithmeticNs2780 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → ArtinGaloisNs2306 Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → IsMatrixAbsZmodExistsPred2 ν = IsMatrixAbsZmodExistsPred2 (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) → IsLinIndepMatrixNcardExistsPred p Λ (IsMatrixAbsZmodExistsPred2 ν)

def IsAbelianHeightsEqPred888 : Prop := AbelianHeightsNs402 → CoreArithmeticNs2494 → AbelianHeightsNs212 → CoreArithmeticNs2780

def CoreArithmeticNs1584 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 10 ^ 8 ≤ p → ArtinGaloisNs2306 Λ → MatrixLinearNs2686 J →
    IsLinIndepMatrixNcardExistsPred p Λ (IsMatrixAbsZmodExistsPred J)

def IsAbelianHeightsEqPred694 : Prop := AbelianHeightsNs402 → IsMatrixPrimeNcardExistsPred → IsPrimeNormLePred2 → CoreArithmeticNs1584

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034
