import Proofs.PolynomialRings.WittSubspaceNs908MvpolyPolyPrime
import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound absDef_130 absDef_346 wittDef wittSubspaceDef_96 IsSubmoduleAbsLtPred WittSubspaceHomNs PrimeStruct134)

def WittTeichmullerPrimeStruct : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)), F ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ N →
  ∀ (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (c : MatrixLinearNs370.AlgClosureLoc6 p),
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => WittVector.teichmuller p (c ^ absDef_346 n k τ l) * x l) F = c ^ N * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x F

def PrimeCoeffStruct : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p), (x coreArithmeticDef_1746).coeff 0 = 1 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ E F) = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x F

def PrimeCoeffStruct4 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (v : WittSubspaceNs46 p), 0 < n →
    (x coreArithmeticDef_1746).coeff 0 = 1 → v * x coreArithmeticDef_1746 = 1 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => v ^ ackermannBound n k τ l * x (Sum.inl l)) P

def PrimeStruct22 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
  wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) E →
  ∀ (m : WittSubspaceNs46 p) (z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p), m * z' coreArithmeticDef_1746 = 1 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ z' (wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ E (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => m ^ ackermannBound n k τ l * z' (Sum.inl l)) P = 0

def WittSubspaceNs1038 : Prop := WittSubspaceHomNs → PrimeStruct134 → WittTeichmullerPrimeStruct → PrimeCoeffStruct → PrimeCoeffStruct4 → PrimeStruct22

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
