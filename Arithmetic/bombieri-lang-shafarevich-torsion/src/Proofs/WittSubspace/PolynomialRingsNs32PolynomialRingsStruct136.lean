import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodule

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open WittSubspaceNs70

def PolynomialRingsStruct136 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CoreArithmeticNs30 ι Unit s k),
  IsWittSubspaceLePred48 (polynomialRingsDef_1060 ι κ Unit n s k x)

def PolynomialRingsNs1564 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → IsMvpolyPolySubmoduleLePred6 k Q J ρ →
  logHeightFinrankDef_2 (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def PolynomialRingsNs690 : Prop := PolynomialRingsNs1564 → IsLogLePred80 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CoreArithmeticNs30 ι Unit s k),
    (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC k : ℕ) : ℝ) * (logHeightFinrankDef_2 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k ((Q + 1) * constantSizeC k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ →
    LogStruct30 (polynomialRingsDef_1060 ι κ Unit n s k x) Q J q M (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl)
      (IsAbsLePred42 (s := s) (k := k) n e pl)

def WittSubspaceNs598 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittSubspaceNs46 p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → WittSubspaceNs46 p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : WittSubspaceNs46 p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : WittSubspaceNs46 p) ^ IsAbsLePred42 (s := s) (k := k) n e pl v l *
      mvpolyPolyDef_328 (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)))^[n - absDef_140 ι κ Unit n s l]
        (σ (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
