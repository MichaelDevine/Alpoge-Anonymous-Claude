import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210Part3
import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard

namespace Arithmetic2.PolynomialRingsNs1992

def polynomialRingsDef_1092 (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def abelianHeightsDef_770 (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def polynomialRingsDef_326 (s m l : ℕ) : ℕ := polynomialRingsDef_1092 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def mvpolyPolyDef_960 (l : ℕ) : ℕ := polynomialRingsDef_326 (E.CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (E.CoreArithmeticNs156.coreArithmeticDef_260 l) l

end Arithmetic2.PolynomialRingsNs1992

open MvPolynomial
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

def IsPrimeEqZeroPred14 (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], abelianHeightsDef_770 d n M < p →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : CoreArithmeticNs16 K (primeDef_54 d n)), 0 < θ → Q ∈ IsSubmoduleAbsLePred p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ abelianHeightsDef_770 d n M) →
        Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → Q = 0

def IsMvpolyPolyPrimeLePred4 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ IsSubmoduleAbsLePred p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ'

def IsMvpolyPolyPrimeExistsPred14 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 r (m + 1))) (γ : ℝ), 1 ≤ N → polynomialRingsDef_1092 r m N < p → Q ≠ 0 →
      Q ∈ submoduleAbsDef_16 p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ polynomialRingsDef_1092 r m N ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsIdealSuppAbsExistsPred p (2 * (r * m) + 1 + r) Q

def PolynomialRingsNs1714 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], IsMvpolyPolyPrimeExistsPred14 p K

def IsPrimeExistsPred152 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ TensorLiouvilleNs122 p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def MatrixLinearNs2590 : Prop := ∀ s m l : ℕ, 0 < s → IsPrimeExistsPred152 s m l →
    WittSubspaceNs70.IsArtinGaloisPropPred28 (s + 1) l m (polynomialRingsDef_326 s m l)

end Arithmetic2.PolynomialRingsNs1992
