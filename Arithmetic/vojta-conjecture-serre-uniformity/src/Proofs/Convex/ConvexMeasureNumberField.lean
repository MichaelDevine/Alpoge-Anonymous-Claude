module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs4
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs3002.AuxNs85
open aux_sym_5167.AuxNs3002 Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Matrix
open scoped nonZeroDivisors Classical

def numberFieldPlaceIdealDef_4 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def numberFieldPlaceDef_14 {K : Type} [Field K] [NumberField K] {n : ℕ} (e : FinitePlace K → Fin n → ℤ) : Set (Fin n → K) :=
  {x | ∀ w j, size (.inr w) (x j) ≤ numberFieldPlaceIdealDef_4 w ^ (-e w j)}

def numberFieldDef_13 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) : Fin n → mixedSpace K :=
  fun j => mixedEmbedding K (x j)

def numberFieldPlaceMatrixDef_10 {K : Type} [Field K] [NumberField K] {n : ℕ} (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
    (ρ : InfinitePlace K → Fin n → ℝ) : Set (Fin n → mixedSpace K) :=
  {z | ∀ v j, normAtPlace v (∑ i, mixedEmbedding K (M v j i) * z i) ≤ ρ v j}

def matrixDetExpDef_4 : Prop := ∀ (K : Type) [Field K] (f : AbsoluteValue K ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (y : Fin n → ℝ), A.det ≠ 0 → ∃ U : Matrix (Fin n) (Fin n) K, U.BlockTriangular id ∧ (∀ i, U i i = 1) ∧
    ∏ j, (⨆ i, f ((A * U) i j) * exp (y i)) = f A.det * exp (∑ i, y i)

def AuxNs33 : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K))
  (t : FinitePlace K → K), ∀ ε > (0 : ℝ), ∃ a : K, (∀ w ∈ S, size (.inr w) (a - t w) ≤ ε) ∧
    ∀ w ∉ S, size (.inr w) a ≤ 1

def expISupDef_2 : Prop := ∀ (K : Type) [Field K] (f : AbsoluteValue K ℝ), IsNonarchimedean f →
  ∀ (m : ℕ) (b c : Fin m → K) (y : Fin m → ℝ), (∀ i, f (c i) * exp (y i) < ⨆ i, f (b i) * exp (y i)) →
    ⨆ i, f (b i + c i) * exp (y i) = ⨆ i, f (b i) * exp (y i)

def numberFieldPlaceMatrixDef_7 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (g : AuxStruct2 K n),
  ∃ (U : Matrix (Fin n) (Fin n) K) (e : FinitePlace K → Fin n → ℤ), U.det = 1 ∧ (Function.support e).Finite ∧
    (∀ x ∈ numberFieldPlaceDef_14 e, ∀ w j, size (.inr w) (((g.A (.inr w) * U) *ᵥ x) j) * exp (g.y (.inr w) j) ≤ 1) ∧
    ∑ᶠ w, ∑ j, (e w j : ℝ) * log (numberFieldPlaceIdealDef_4 w) ≤
      ∑ᶠ w : FinitePlace K, (log (size (.inr w) (g.A (.inr w)).det) + ∑ j, g.y (.inr w) j) +
        n * ∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (numberFieldPlaceIdealDef_4 w)

def AuxNs4653 : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ numberFieldPlaceIdealDef_4 w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = exp (∑ᶠ w, (e w : ℝ) * log (numberFieldPlaceIdealDef_4 w))

def measureNumberFieldEnnrealDef : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (I : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
  ∃ (L : AddSubgroup (Fin n → mixedSpace K)) (F : Set (Fin n → mixedSpace K)),
    (L : Set (Fin n → mixedSpace K)) = numberFieldDef_13 '' {x | ∀ j, x j ∈ (I j : FractionalIdeal (𝓞 K)⁰ K)} ∧
    IsAddFundamentalDomain L F volume ∧
    volume F = ENNReal.ofReal ((2 ^ (-(nrComplexPlaces K : ℤ)) * √|(discr K : ℝ)|) ^ n *
      ∏ j, (FractionalIdeal.absNorm (I j : FractionalIdeal (𝓞 K)⁰ K) : ℝ))

def measureNumberFieldPlaceDef : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : FinitePlace K → Fin n → ℤ),
  (Function.support e).Finite → ∃ (L : AddSubgroup (Fin n → mixedSpace K)) (F : Set (Fin n → mixedSpace K)),
    (L : Set (Fin n → mixedSpace K)) = numberFieldDef_13 '' numberFieldPlaceDef_14 e ∧ IsAddFundamentalDomain L F volume ∧
    volume F ≤ ENNReal.ofReal ((2 ^ (-(nrComplexPlaces K : ℤ)) * √|(discr K : ℝ)|) ^ n *
      exp (∑ᶠ w, ∑ j, (e w j : ℝ) * log (numberFieldPlaceIdealDef_4 w)))

def measureMatrixDetDef : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ), M.det ≠ 0 → (∀ j, 0 < ρ j) →
  volume {z : Fin n → ℝ | ∀ j, |(M *ᵥ z) j| ≤ ρ j} = ENNReal.ofReal (|M.det|⁻¹ * ∏ j, 2 * ρ j)

def measureMatrixDetDef_2 : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (ρ : Fin n → ℝ), M.det ≠ 0 →
  (∀ j, 0 < ρ j) → volume {z : Fin n → ℂ | ∀ j, ‖(M *ᵥ z) j‖ ≤ ρ j} =
    ENNReal.ofReal ((‖M.det‖ ^ 2)⁻¹ * ∏ j, π * ρ j ^ 2)

def convexNumberFieldPlaceDef : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
  (ρ : InfinitePlace K → Fin n → ℝ), (∀ v, (M v).det ≠ 0) →
    IsCompact (numberFieldPlaceMatrixDef_10 M ρ) ∧ Convex ℝ (numberFieldPlaceMatrixDef_10 M ρ) ∧ ∀ z ∈ numberFieldPlaceMatrixDef_10 M ρ, -z ∈ numberFieldPlaceMatrixDef_10 M ρ

def measureNumberFieldPlaceDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
  (ρ : InfinitePlace K → Fin n → ℝ), (∀ v, (M v).det ≠ 0) → (∀ v j, 0 < ρ v j) →
    volume (numberFieldPlaceMatrixDef_10 M ρ) = ENNReal.ofReal (∏ v, (size (.inl v) (M v).det)⁻¹ *
      ∏ j, if v.IsReal then 2 * ρ v j else π * ρ v j ^ 2)

def auxDef_6572 : Prop := matrixDetExpDef_4 → AuxNs33 → expISupDef_2 → numberFieldPlaceMatrixDef_7
def auxDef_4514 : Prop := AuxNs4653 → measureNumberFieldEnnrealDef → measureNumberFieldPlaceDef
def auxDef_12897 : Prop := measureMatrixDetDef → measureMatrixDetDef_2 → measureNumberFieldPlaceDef_2
def auxDef_6404 : Prop := numberFieldPlaceMatrixDef_7 → measureNumberFieldPlaceDef → convexNumberFieldPlaceDef → measureNumberFieldPlaceDef_2 → numberFieldLogDef_9

end aux_sym_5167.AuxNs3002.AuxNs85
