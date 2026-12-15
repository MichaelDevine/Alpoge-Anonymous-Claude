import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2
import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184Part2
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart3
import Proofs.WittSubspace.ArtinGaloisNs60Frames2Part2
import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186Part2
import Proofs.CoreArithmetic.AllDegreesFormFinrankLog14Part2
import Proofs.WittSubspace.WittSubspaceNs60HomogenizeSpecialize

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial NumberField Module Height Arithmetic2.V WittSubspaceNs70
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.CoreArithmeticNs174 (WittSubspaceNs76 IsMvpolyPolyPropPred184)
open Arithmetic2.V.ArtinGaloisNs60 (Frames2 tensorLiouvilleDef_6 IsMvpolyPolyPropPred186 MvpolyPolyIdealStruct56 Dominates)

def mvpolyPolyIdealDef_30 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + discrFinrankLogDef_4 F

def ArtinGaloisNs3092 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ logHeightFinrankDef_2 u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * finrankLogDef_14 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def InfPlaceFinrankLogStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * finrankLogDef_14 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def PolynomialRingsNs52 : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → mvpolyPolyIdealDef_30 B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        IsMvpolyPolyExistsPred246 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcStatement.Pair} (𝒰 : Frames2 P)
end Descent

def WittSubspaceStruct50 : Prop := ∀ (F : Type) [Field F] [NumberField F], mvpolyPolyIdealDef_30 1 F = finrankLogDef_14 F ∧
  ∀ B : ℕ, 1 ≤ mvpolyPolyIdealDef_30 B F ∧ artinGaloisDef_10 B F = B * mvpolyPolyIdealDef_30 B F ∧ ∀ B', B ≤ B' → mvpolyPolyIdealDef_30 B F ≤
      mvpolyPolyIdealDef_30 B' F
def WittSubspaceNs490 : Prop := InfPlaceIdealNormIdealStruct10 → ArtinGaloisNs3092
def WittSubspaceNs380 : Prop := InfPlaceIdealNormIdealStruct18 → InfPlaceFinrankLogStruct2

end Arithmetic2.AllDegreesForm.WittSubspaceNs612

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open AbcStatement (ht)
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)

structure MvpolyPolyStruct200 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  IsLogPrimeEqPred : mvpolyPolyIdealDef_30 B F ≤ ρ * J
  small : ∀ g, logHeightFinrankDef_2 (c g) ≤ ρ * J
  size : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k
  artin_galois_ne_zero_of_matrix_det_lem : abelianHeightsDef_36 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, abelianHeightsDef_36 c (z ∘ .inl) den * z (.inr l) = abelianHeightsDef_36 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ logNorm M ≤ k * J

def WittSubspaceNs1034 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def WittSubspaceStruct234 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * finrankLogDef_14 F ≤ X →
  ∃ a : 𝓞 F, logHeightFinrankDef_2 a ≤ X + 1 ∧ X - 1 ≤ logNorm (1 + a * g)

def WittSubspaceStruct220 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ logHeightFinrankDef_2 δ ≤
    3 * finrankLogDef_14 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

abbrev MvpolyPolyAbsStruct (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def mvpolyPolyAbsDef_8 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (MvpolyPolyAbsStruct α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def IsAbsPropPred38 {α β μ : Type} (u : α) : ℕ → MvpolyPolyAbsStruct α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def IsAbsPropPred4 (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def InfPlaceFinPlaceFinrankStruct12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
  ∑ i, ht (z i) + 2 * finrankLogDef_14 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ logHeightFinrankDef_2 (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ logHeightFinrankDef_2 (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * finrankLogDef_14 F)

def InfPlaceCardSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, logHeightFinrankDef_2 (y f) ≤ (Fintype.card φ + 2) * finrankLogDef_14 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def FinPlaceCardSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ logHeightFinrankDef_2 M ≤ 4 * finrankLogDef_14 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), logHeightFinrankDef_2 a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * finrankLogDef_14 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def WittSubspaceNs50 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrankLogDef_14 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHeightFinrankDef_2 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHeightFinrankDef_2 (w f s i) ≤ ν) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν' ∧ logHeightFinrankDef_2 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHeightFinrankDef_2 U ≤
          N * J ∧ M ≠ 0 ∧
      logHeightFinrankDef_2 M ≤ N * finrankLogDef_14 F ∧ logHeightFinrankDef_2 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infPlaceFinPlaceDef_2 β a b / finrank ℚ F ≤ logNorm U + N * finrankLogDef_14 F

def WittSubspaceNs466 : Prop := InfPlaceIdealNormIdealStruct10 → WittSubspaceStruct234
def WittSubspaceNs366 : Prop := InfPlaceIdealNormIdealStruct18 → WittSubspaceStruct220
def WittSubspaceNs222 : Prop := InfPlaceIdealNormIdealStruct18 → InfPlaceFinPlaceFinrankStruct12
def IsWittSubspaceEqPred912 : Prop := InfPlaceIdealNormIdealStruct10 → InfPlaceCardSumStruct
def WittSubspaceNs1024 : Prop := InfPlaceIdealNormIdealStruct10 → InfPlaceIdealNormIdealStruct18 → FinPlaceCardSumStruct

end Arithmetic2.AllDegreesForm.WittSubspaceNs612

end
