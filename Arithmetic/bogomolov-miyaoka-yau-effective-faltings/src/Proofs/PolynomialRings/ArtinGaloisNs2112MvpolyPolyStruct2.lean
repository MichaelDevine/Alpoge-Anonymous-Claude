import Proofs.CoreArithmetic.ArtinGaloisNs2112CoreArithmeticIff
import Proofs.PolynomialRings.AbelianHeightsNs186MatrixLinearEq

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height IntermediateField
open Arithmetic2.WittSubspaceNs904 (IsPolynomialRingsEqZeroPred22 CoreArithmeticNs1794)

namespace Arithmetic2.ArtinGaloisNs2112

def MvpolyPolyValStruct2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m r β : ℕ) (τ : Fin p → K)
  (f : Fin (p + 1) → K) (t : Fin r → k) (D : Fin p → Derivation k K K) (u : Fin β → Fin p → K) (S : Finset k)
  (T₀ : Finset K), (⊤ : IntermediateField ℚ k).FG → IsTranscendenceBasis ℚ t → AlgebraicIndependent k τ → f 0 ≠ 0 →
  AlgebraicIndependent k (fun l : Fin p => f l.succ / f 0) → (∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i)) →
  (∀ a i, D a (τ i) = if a = i then 1 else 0) →
  (∀ b, WittSubspaceNs904.matrixDetDerivDef D (u b) ≠ 0 ∧ ∀ i, u b i ∈ adjoin k (Set.range τ ∪ Set.range f)) →
  (∀ a ∈ T₀, IsAlgebraic (adjoin k (Set.range τ)) a) → ∃ G₀ : Finset K, T₀ ⊆ G₀ ∧
    (∀ a ∈ G₀, a ∈ T₀ ∨ a ∈ adjoin k (Set.range τ ∪ Set.range f)) ∧ ∀ (C₁ : ℝ) (d : ℕ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (B : ℝ), finrank ℚ F = d → 0 ≤ B → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ q : ℚ, (q : K) ∈ z.A) → (∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * infPlaceFinPlaceDef_4 (fun c => z.val (WittSubspaceNs904.matrixDetDerivDef D (u c))) (fun c i => z.val (u c i)) a b +
          C₁ * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + B)) → ∀ a ∈ G₀, logHeight₁ (z.val a) ≤
            C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + B)

def IsFinPlaceFinrankMvpolyExistsPred : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X)
  (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E) (f : Fin (p + 1) → E) (T₀ : Finset E), HasTrdeg L E p →
  Δ.IsFinPlaceEqZeroPred m (fun a => (τ a : K)) (fun i => (f i : K)) → ∃ (r : ℕ) (t : Fin r → L) (G : Finset K) (G₀ : Finset E),
    AlgebraicIndependent ℚ t ∧ T₀ ⊆ G₀ ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F)
      (T : Finset F), finrank ℚ F = d → IsPolynomialRingsEqZeroPred22 z G → (∀ a ∈ G₀, (a : K) ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.IsCoreArithmeticIffPred6.ArtinGaloisNs20 z w) → ∀ a ∈ G₀, logHeight₁ (z.val (a : K)) ≤
        C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap L K (t i))) + ∑ c ∈ T, logHeight₁ c)

def WittSubspaceNs820 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X) (F N : Type)
  [Field F] [Algebra F L] [Field N] [NumberField N] (s : CoreArithmeticNs62 K F) (π : CoreArithmeticNs62 F N) (y : Fin (X.M + 1) → F)
  (T : Finset F) (w : FinitePlace N), ArtinGaloisNs2552 X s.A s.φ y → ArtinGaloisNs2166 Δ T y → CoreArithmeticNs1794 π →
  (∀ j l, aeval X.x (Δ.eqn j l) ∈ artinGaloisDef_1174 X F) → (∀ c ∈ T, c ∈ π.A ∧ w (π.val c) ≤ 1) →
    Δ.IsCoreArithmeticIffPred6.ArtinGaloisNs20 (WittSubspaceNs904.AbelianHeightsNs186.comp π s) w

end Arithmetic2.ArtinGaloisNs2112
