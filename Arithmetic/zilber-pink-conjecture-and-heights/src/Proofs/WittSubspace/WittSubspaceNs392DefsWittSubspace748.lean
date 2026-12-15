import Proofs.CoreArithmetic.WittSubspaceNs392MatrixLinearNs108
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092
import Proofs.WittSubspace.WittSubspaceNs404Matrix228Part2
import Foundations.TensorSpectrum.WittJetPolynomialsMatrixLinearLePart2
import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSumPart2
import Foundations.WittJets.WittJetPolynomialsWittSubspace328Part2

namespace Arithmetic2.WittSubspaceNs392
def wittSubspaceDef_748 (l : ℕ) : ℕ := 2 ^ (l - 3)
def coreArithmeticDef_1962 (l : ℕ) : ℕ := (16 * l + 34) * (wittSubspaceDef_748 l + 1) ^ 2
def wittMvpolyPolyDef_88 (l : ℕ) : ℕ := PolynomialRingsNs1992.polynomialRingsDef_1092 2 (wittSubspaceDef_748 l) (coreArithmeticDef_1962 l)
end Arithmetic2.WittSubspaceNs392

open MvPolynomial
noncomputable section
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def wittMatrixDef_20 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) :=
  ev K _ (WittJetPolynomials.arithmeticAction B' (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K))
def artin_galois_eq_lem_7100 (e : ℕ) : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff 0) *
      WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff ^ e, threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 1]
def abelianHeightsDef_224 (e : ℕ) : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :=
  ![threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2, threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0]
def IsSuppLePred (e g : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) : Prop :=
  ∀ a ∈ (artin_galois_eq_lem_7100 p K m e Q).support, g + absDef_436 p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def wittSubspaceDef_368 (p m : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def IsWittMatrixPrimeLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))), ∀ b ∈ (wittMatrixDef_20 p K m B' (monomial a 1)).support,
    absDef_436 p b 0 + absDef_436 p b 1 = absDef_436 p a 0 + absDef_436 p a 1 ∧ wittSubspaceDef_368 p m b ≤ wittSubspaceDef_368 p m a

def IsPrimeSuppLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))),
  (∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = absDef_436 p a 0 ∧ absDef_436 p b 1 = absDef_436 p a 1 ∧
    wittSubspaceDef_368 p m b ≤ wittSubspaceDef_368 p m a) ∧ IsSuppLePred p K m 1 0 (monomial a 1)

def PolynomialRingsLinearNs2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → ConvexMeasureNs326 q m D i N T →
  ∃ P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)), P ≠ 0 ∧ P ∈ submoduleAbsDef_16 p _ K 1 N ∧ ∀ v, wittMatrixDef_20 p K m (B' v) P ∈ IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 {0}) (D + i) ∧
    ∀ e, 1 ≤ e → IsSuppLePred p K m e ((e - 1) * (D * p ^ m)) (wittMatrixDef_20 p K m (B' v) P)

def IsPrimeDvdPred18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))),
  ¬ p ∣ e → IsSuppLePred p K m e g Q → X (submoduleDef_8 m) ^ g ∣ ev K _ (abelianHeightsDef_224 p K m e) Q

def IsWittMatrixPrimeDvdPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))), B' * B = 1 →
  X (submoduleDef_8 m) ^ g ∣ ev K _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) P →
  X (submoduleDef_8 m) ^ g ∣ X (submoduleDef_8 m) ^ ((e + m) * (absDef_436 p I 0 + absDef_436 p I 1)) * ev K _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) (D p K I P)

def WittSubspaceDegreeNs4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → ConvexMeasureNs326 3 m D i N T → ∃ P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)), P ≠ 0 ∧ P ∈ submoduleAbsDef_16 p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleDef_190 p K m v e ((e - 1) * D)

def IsWittSubspaceEqPred670 : Prop := IsSumLePred48 → IsWittMatrixPrimeLePred → IsPrimeSuppLePred → PolynomialRingsLinearNs2
def IsWittSubspaceEqPred466 : Prop := PolynomialRingsLinearNs2 → IsPrimeDvdPred18 → IsWittMatrixPrimeDvdPred → WittSubspaceDegreeNs4
def IsDetEqPred : Prop := IsLogLePred48 → WittSubspaceDegreeNs4 → PolynomialRingsNs1992.PolynomialRingsNs1714 → IsMvpolyPolyCardExistsPred34 4 wittSubspaceDef_748 wittMvpolyPolyDef_88

theorem polynomial_rings_prop_of_det_lem_2 (mean : IsSumExistsPred142) (tail : IsSumLePred100) (pole : IsCoreArithmeticEqPred974) (count : IsCoreArithmeticEqPred808)
    (exp_eventually_lem_18 : IsLogLePred48) (frame : IsWittMatrixPrimeLePred) (artin_galois_eq_lem_7100 : IsPrimeSuppLePred) (ex : IsWittSubspaceEqPred670) (abelianHeightsDef_224 : IsPrimeDvdPred18)
    (deriv : IsWittMatrixPrimeDvdPred) (aux : IsWittSubspaceEqPred466) (cert : IsDetEqPred) :
    WittSubspaceDegreeNs4 ∧ (PolynomialRingsNs1992.PolynomialRingsNs1714 → IsMvpolyPolyCardExistsPred34 4 wittSubspaceDef_748 wittMvpolyPolyDef_88) :=
  have h := aux (ex (count mean (pole tail)) frame artin_galois_eq_lem_7100) abelianHeightsDef_224 deriv
  ⟨h, cert exp_eventually_lem_18 h⟩

end Arithmetic2.WittSubspaceNs392
