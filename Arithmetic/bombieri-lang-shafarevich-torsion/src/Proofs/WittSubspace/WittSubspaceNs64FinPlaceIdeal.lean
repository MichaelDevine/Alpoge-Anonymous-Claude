import Proofs.CoreArithmetic.WittSubspaceNs64CoreArithmeticExists
import Proofs.WittSubspace.WittSubspaceNs64WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186
import Proofs.WittSubspace.AbelianHeightsStateNsLogHeightSubmodule

noncomputable section
namespace Arithmetic2.WittSubspaceNs64
open PlacedTensorLiouville MvPolynomial NumberField Height Module AbcStatement V V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def IsFinPlaceIdealNormIdealExistsPred : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def WittSubspaceNs920 : Prop := WittSubspaceNs6 → FinPlaceIdealNormIdealStruct6 → IsFinPlaceIdealNormIdealExistsPred

def IsInfPlaceFinPlaceLogHeightExistsPred2 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → WittSubspaceNs76 Φ B s) (b' : FinitePlace F → WittSubspaceNs76 Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a' b'
def IsWittSubspaceEqPred548 : Prop :=
  InfPlaceFinPlaceLogHeightStruct → FinPlaceIdealNormIdealStruct6 → IsFinPlaceIdealNormIdealExistsPred → LogStruct26 → LogStruct2 → IsInfPlaceFinPlaceLogHeightExistsPred2

def IsMvpolyPolyIdealExistsPred174 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (WittSubspaceNs76 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → IsMvpolyPolyPropPred184 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → WittSubspaceNs76 Φ B s) (b : FinitePlace F → WittSubspaceNs76 Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 →
          (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b →
          IsMvpolyPolyExistsPred246 e (r * J) t
def IsWittSubspaceEqPred1412 : Prop :=
  WittSubspaceNs48.WittMvpolyPolyStruct24 → WittSubspaceEvalNs10 → InfPlaceFinPlaceLogHeightStruct → (IsMvpolyPolyIdealLtPred12 fun _ _ _ => True) → IsMvpolyPolyIdealExistsPred174

def IsMvpolyPolyIdealExistsPred60 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → PolyDerivProdStruct 𝓜 I → IsPolyDerivMvpolyExistsPred 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          abelianHeightsDef_36 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝓜.W = 0 → (∀ f, abelianHeightsDef_36 c t 𝓜.dl * v f = mvpolyPolyDef_1352 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → IsMvpolyPolyExistsPred246 e (r * J) t
def IsWittSubspaceEqPred698 : Prop :=
  MvpolyPolyIdealStruct122 → IsMvpolyPolyIdealExistsPred174 → AbsStruct90 → IsInfPlaceFinPlaceLogHeightExistsPred2 → ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → IsMvpolyPolyIdealExistsPred60

def IsFinrankExistsPred110 : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          IsMvpolyPolyExistsPred246 e (c * J) fun i => z.val (X.T i)
def IsWittSubspaceEqPred296 : Prop := ArtinGaloisNs3096.IsConvexMeasureExistsPred10 → IsMvpolyPolyIdealExistsPred60 → IsFinrankExistsPred110

def IsLogHeightDiscrFinrankExistsPred10 : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : CoreArithmeticNs62 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def IsWittSubspaceEqPred726 : Prop := AbelianHeightsStruct214 → CoreArithmeticNs220 → IsFinrankExistsPred110 → IsLogHeightDiscrFinrankExistsPred10

def IsWittSubspaceEqPred1158 : Prop := IsLogHeightDiscrFinrankExistsPred10 → IsCoreArithmeticExistsPred356
def IsWittSubspaceExistsPred154 : Prop := AbelianHeightsStateNs.IsInfPlaceFinPlaceExistsPred8 → IsLogHeightDiscrFinrankExistsPred10 →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), AbelianHeightsStateNs.IsMvpolyPolyFinrankNeZeroPred2 True Set.univ e (fun n _ => B n) C

end Arithmetic2.WittSubspaceNs64
