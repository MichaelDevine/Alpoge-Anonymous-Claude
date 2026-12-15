import Proofs.ArtinGalois.LevelSevenNaturalRadical
import Proofs.WittSubspace.LevelSevenLam

noncomputable section
namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

def Full : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | IsPolynomialRingsPropPred2 s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def IsAbsExistsPred44 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | IsPolynomialRingsPropPred2 s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def IsAbsExistsPred24 : Prop := NatDegStruct20 fun u => ConvexMeasureNs78 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ CoreArithmeticNs3616 u {s | IsPolynomialRingsPropPred2 s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def IsAbsExistsPred242 : Prop := NatDegStruct20 fun u => ∀ T, Cone T → ConvexMeasureNs78 u T →
  CoreArithmeticNs3616 u {s | IsPolynomialRingsPropPred2 s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def IsCoreArithmeticEqPred2434 : Prop := IsCoreArithmeticEqPred2006 → IsWittSubspaceEqZeroPred12 → IsAbsExistsPred24
def IsCoreArithmeticEqPred602 : Prop := IsCoreArithmeticEqPred2006 → IsSumExistsPred52 → IsAbsExistsPred242
def IsCoreArithmeticEqPred2704 : Prop := Plane → IsArtinGaloisNeZeroPred22 → WittSubspaceNs1140 → IsAbsEqZeroPred38 → IsAbsExistsPred24 → Full
def IsCoreArithmeticEqPred1330 : Prop := Plane → IsArtinGaloisNeZeroPred22 → WittSubspaceNs1140 → IsAbsEqZeroPred38 → IsAbsExistsPred242 → Full → IsAbsExistsPred44

end Arithmetic2.LevelSeven
