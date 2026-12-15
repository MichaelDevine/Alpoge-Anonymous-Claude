module
public import Proofs.MatrixLinear.AbelianHeightsFieldSeparableEqPred10

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial KaehlerDifferential

def IsPrimeBijEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (matrixLinearDef_1404 p x)

def IsPrimeSeparableBijEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (matrixLinearDef_1404 p x) →
    Function.Bijective (matrixLinearDef_1404 p fun j => algebraMap E L (x j))

def IsPrimeBijEqPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparableEqPred10 k x →
    Function.Bijective (matrixLinearDef_1404 p x)

def IsMatrixLinearEqPred520 : Prop := IsPrimeBijEqPred → IsPrimeSeparableBijEqPred → IsPrimeBijEqPred2

def LinIndepSubmoduleStruct8 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def IsLinIndepSubmoduleSeparableEqPred : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def LinIndepSubmoduleStruct4 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    IsSeparableEqPred10 k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def IsMatrixLinearEqPred620 : Prop := LinIndepSubmoduleStruct8 → IsLinIndepSubmoduleSeparableEqPred → LinIndepSubmoduleStruct4

def IsPrimeSumMemPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def IsPrimeIffPred18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparableEqPred10 k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def IsMatrixLinearEqPred988 : Prop := IsPrimeBijEqPred2 → LinIndepSubmoduleStruct4 → IsPrimeIffPred18

def IsPrimeProdExistsPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparableEqPred10 k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], WittMvpolyPolyStruct6 k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def IsMatrixLinearEqPred100 : Prop :=
  IsPrimeBijEqPred2 → LinIndepSubmoduleStruct4 → IsPrimeSumMemPred4 → IsPrimeProdExistsPred4

def IsWittMvpolyPolyEqPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    wittMvpolyPolyDef_40 p k F 0 = IsWittSubspaceLtPred k (core_arithmetic_le_lem_82 p k F)

def IsWittMvpolyPolyEqPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (wittMvpolyPolyDef_40 p k F 1) = IsWittSubspaceLtPred k (pderiv j (core_arithmetic_le_lem_82 p k F)) ^ p

def IsWittMvpolyPolyEqPred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    mvpolyPolyDerivDef_58 p k j (wittMvpolyPolyDef_40 p k F 1) =
      -(wittMvpolyPolyDef_40 p k F 0) ^ (p - 1) * pderiv (j, 0) (wittMvpolyPolyDef_40 p k F 0)

def IsWittMvpolyPolyExistsPred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    WittMvpolyStruct4 p k ξ G →
    Function.Injective (wittMvpolyDef_20 p k ξ G) ∧
    LinearMap.range (wittMvpolyDef_20 p k ξ G) = LinearMap.ker (wittMvpolyDef_26 p k ξ G) ∧
    Function.Surjective (wittMvpolyDef_26 p k ξ G) ∧
    Module.finrank K (WittMvpolyPolyStruct4 p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ WittMvpolyPolyStruct4 p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        wittMvpolyDef_26 p k ξ G (wittMvpolyDef_44 p k ξ G F) = φ (D k K (mvpolyPolyDef_778 p k ξ F))

def IsMatrixLinearEqPred1482 : Prop := IsWittMvpolyPolyEqPred8 → IsWittMvpolyPolyExistsPred16

def WittPrimeNatDegStruct : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    WittMvpolyStruct4 p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (mvpolyPolyDef_778 p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (mvpolyPolyDef_778 p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (wittMvpolyDef_20 p k ξ G 1) (fun j => wittMvpolyDef_44 p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (wittMvpolyDef_20 p k ξ G 1) (fun j => wittMvpolyDef_44 p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (mvpolyPolyDef_778 p k ξ F) = ∑ j, c j • D k K (mvpolyPolyDef_778 p k ξ (F' j)) →
        wittMvpolyDef_44 p k ξ G F - ∑ j, c j ^ p • wittMvpolyDef_44 p k ξ G (F' j) ∈ LinearMap.range (wittMvpolyDef_20 p k ξ G)

def WittSubspaceReductionNs : Prop := IsWittMvpolyPolyExistsPred16 → WittPrimeNatDegStruct

def IsWittMvpolyPolyEqPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    sumDef_612 p k ξ (IsWittMvpolyPolyLtPred p k ξ F) =
      (-(mvpolyPolyDef_778 p k ξ F ^ (p - 1) • D k K (mvpolyPolyDef_778 p k ξ F)), 0)

def IsMatrixLinearEqPred718 : Prop :=
  IsWittMvpolyPolyEqPred4 → IsWittMvpolyPolyEqPred8 → IsWittMvpolyPolyEqPred14 → IsWittMvpolyPolyEqPred2

def IsWittMvpolyPolyEqZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), WittMvpolyPolyStruct6 k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (sumDef_612 p k ξ (∑ i, u i ^ p • IsWittMvpolyPolyLtPred p k ξ (V i))).2 = 0 ∧
      C (sumDef_612 p k ξ (∑ i, u i ^ p • IsWittMvpolyPolyLtPred p k ξ (V i))).1 =
        -∑ i, u i • D k K (mvpolyPolyDef_778 p k ξ (V i))

def IsMatrixLinearEqPred258 : Prop := IsWittMvpolyPolyEqPred2 → IsWittMvpolyPolyEqZeroPred

def IsMatrixLinearEqPred1652 : Prop :=
  IsPrimeIffPred18 ∧ IsPrimeProdExistsPred4 ∧ IsWittMvpolyPolyEqPred4 ∧ IsWittMvpolyPolyEqPred8 ∧
    IsWittMvpolyPolyEqPred14 ∧ IsWittMvpolyPolyExistsPred16 ∧ WittPrimeNatDegStruct ∧ IsWittMvpolyPolyEqPred2 ∧ IsWittMvpolyPolyEqZeroPred

end Arithmetic2.AbelianHeights
