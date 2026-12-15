import Proofs.WittSubspace.WittSubspaceNs430PadicNormAbs
import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMemPart2
import Proofs.WittSubspace.ExplicitBoundsMatrixDet90

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs430.WittSubspaceNs58
open NumberField Module AbcStatement Filter MvPolynomial

def IsLogLePred30 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def SumStruct56 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → ExplicitBounds.MatrixLinearNs2526.TorusFourierNs6 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def PolynomialRingsStruct144 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (inf_place_fld_8 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis inf_place_fld_8 T₀ → (∀ x ∈ inf_place_fld_8, j x ∈ κ) →
    ExplicitBounds.MatrixLinearNs2526.TorusFourierNs6 inf_place_fld_8 D₀ T₀ → ExplicitBounds.MatrixLinearNs2526.TorusFourierNs6 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def IsFinPlaceIdealNormIdealExistsPred2 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = padicNormAbsPrimeDef (some (e w)) x

open Classical in
def LogPrimeSumStruct : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', Arithmetic2.V.infPlaceFinPlaceDef_4 j u a b' = ∑ᶠ w,
    (Real.log (padicNormAbsPrimeDef w (j (b w))) - w.elim 0 fun q => if ∃ k,
        padicNormAbsPrimeDef w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def IsPolynomialRingsEqPred278 : Prop := Arithmetic2.V.MatrixLinearNs2526.PolynomialRingsStruct226 → SumStruct56 ∧ PolynomialRingsStruct144
def IsPolynomialRingsEqPred566 : Prop := IsFinPlaceIdealNormIdealExistsPred2 → LogPrimeSumStruct

end ExplicitBounds.WittSubspaceNs430.WittSubspaceNs58
