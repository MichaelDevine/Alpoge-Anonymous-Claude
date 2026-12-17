module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

def matrixLinIndepZmodDef (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
    p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
    LinearIndependent ℂ fun i m => weierstrassZmodComplexDef_3 Λ (S i m)

def AuxNs6815 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def AuxNs6721 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)), AuxStruct253 Λ → 0 ∉ s →
    ∑ a ∈ s, ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4

def auxDef_359 : Prop := AuxNs6443 → AuxNs6815 → AuxNs6721

def AuxNs4396 : Prop :=
  ∀ (ι X : Type) [Fintype ι] (F : ι → X → ℂ) (x : ι → X), ∃ s : Finset ι,
    LinearIndependent ℂ (fun i : s => F i) ∧
      ‖∑ i, F i (x i)‖ ^ 2 ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2

def auxDef_13033 : Prop := AuxNs506 → AuxNs4396

def AuxNs4652 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (ι : Type) [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (δ : ℂ),
    AuxStruct253 Λ → (∀ i m, 0 ∉ S i m) → (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
    (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) → (∀ i, weierstrassZmodComplexDef_3 Λ (S i (x i)) = δ) →
    (p : ℝ) ^ 4 * (180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4) ^ 2 ≤ 10 ^ 4 * Fintype.card ι * A.ncard * ‖δ‖ ^ 2 →
      matrixLinIndepZmodDef p Λ A

def auxDef_5238 : Prop := AuxNs4396 → AuxNs6721 → AuxNs4652

def zmodDef_9 (p : ℕ) : Fin 2 → ZMod p := Pi.single 0 1

def zmodFinsetDef_8 {p : ℕ} [NeZero p] (u ν : Fin 2 → ZMod p) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => ∃ t : ZMod p, a = u + t • ν

def AuxNs4264 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ZMod p), 3 ≤ p → ν ≠ 0 → (∀ t : ZMod p, zmodDef_9 p ≠ t • ν) →
    ∃ (S : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (matrixZmodDef_41 ν).ncard = p ^ 3 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ matrixZmodDef_41 ν, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ matrixZmodDef_41 ν, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = zmodFinsetDef_8 (zmodDef_9 p) ν

def matrixZmodPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 3 ≤ p → AuxNs6298 J →
    ∃ (S : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
      (x : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (matrixZmodDef_17 J).ncard = p ^ 2 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ matrixZmodDef_17 J, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ matrixZmodDef_17 J, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = {zmodDef_9 p}

def AuxNs2520 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → AuxStruct253 Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → matrixZmodDef_41 ν = matrixZmodDef_41 (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖weierstrassZmodComplexDef_3 Λ (zmodFinsetDef_8 (zmodDef_9 p) ν)‖

def auxDef_3734 : Prop := AuxNs6443 → AuxNs6815 → AuxNs2520

def primeNormDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair), 10 ^ 8 ≤ p → AuxStruct253 Λ →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖weierstrassZmodComplexDef_3 Λ {zmodDef_9 p}‖

def auxDef_5655 : Prop := AuxNs6443 → AuxNs6815 → primeNormDef_5

def AuxNs4743 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → AuxStruct253 Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → matrixZmodDef_41 ν = matrixZmodDef_41 (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) → matrixLinIndepZmodDef p Λ (matrixZmodDef_41 ν)

def auxDef_10753 : Prop := AuxNs4652 → AuxNs4264 → AuxNs2520 → AuxNs4743

def AuxNs2749 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 10 ^ 8 ≤ p → AuxStruct253 Λ → AuxNs6298 J →
    matrixLinIndepZmodDef p Λ (matrixZmodDef_17 J)

def auxDef_8113 : Prop := AuxNs4652 → matrixZmodPrimeDef_3 → primeNormDef_5 → AuxNs2749

end AuxNs3019.AuxNs6114.AuxNs3489
