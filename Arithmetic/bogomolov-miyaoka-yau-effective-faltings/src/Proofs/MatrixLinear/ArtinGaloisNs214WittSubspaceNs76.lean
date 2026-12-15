import Proofs.ArtinGalois.ArtinGaloisNs214Size
import Proofs.CoreArithmetic.ArtinGaloisNs214CoreArithmeticStruct502
import Proofs.ArtinGalois.ArtinGaloisNs214ArtinGalois1342

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214

open CoreArithmeticNs3662 ArtinGaloisNs2148 IntermediateField
open scoped NNReal

def WittSubspaceNs76 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ genus Ω F → IsMatrixLinearEqZeroPred32 X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ (b : ArtinGaloisDefsNs6 L t) (p : ℝ), IsMatrixLinearPropPred54 L X b.1 p →
      artin_galois_exists_of_prod_lem b.1 P N c ≤ w * (matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (IsAbsExistsPred188 X 2 b.1) e) - p)) ∧
    IsMatrixLinearPropPred8 X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : AbelianHeightsStateNs L F' t, C.X = X' → ε * C.matrixLinearDef_800 ≤ ht L t i P - ht L t i N

def ContainsSpecialLinear : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (X : Frame Ω F), 2 ≤ genus Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    IsMatrixLinearPropPred8 X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : AbelianHeightsStateNs L F' t, C.X = X' → ht L t i χ ≤ c * C.matrixLinearDef_800

def PolynomialRingsNs70 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F],
  2 ≤ genus Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (artinGaloisDef_1342 k Ω F) Ω) F₀)
    (_ : MatrixLinearNs232 (algebraicClosure (artinGaloisDef_1342 k Ω F) Ω) F₀) (j : F₀ →+* F),
      MatrixLinearNs2546 (algebraMap (algebraicClosure (artinGaloisDef_1342 k Ω F) Ω) Ω) j

structure MatrixLinearNs708 (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * genus Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, ConvexMeasureNs16 F σ
  core_arithmetic_eq_lem_5498 : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def IsMatrixLinearPropPred84 (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [MatrixLinearNs232 Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), MatrixLinearNs708 k Ω F x δ → 10 ^ 20 ≤ genus Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure MvpolyPolyStruct (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def matrixDetDef_42 (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def IsLinIndepSubmoduleExistsPred8 : Prop := IsMatrixLinearPropPred84 fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), IsMatrixLinearEqZeroPred32 X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), MvpolyPolyStruct k O z →
      ∃ (t : K) (L : Subfield Ω) (b : ArtinGaloisDefsNs6 L (algebraMap K Ω t)), t ∈ O ∧ CoreArithmeticValuesNs L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ matrixDetDef_42 δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : ArtinGaloisDefsNs6 L (algebraMap K Ω t), b.ConvexMeasureNs1152 σ b' ∧ IsMatrixLinearPropPred54 L X b'.1
          (matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (IsAbsExistsPred188 X 2 b'.1) e) - matrixLinearDef_900 (b'.1 (J / algebraMap K Ω (matrixDetDef_42 δ t z))))

def CoreArithmeticNs48 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (X : Frame Ω F),
  3 ≤ genus Ω F → IsMatrixLinearEqZeroPred32 X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), CoreArithmeticValuesNs L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : MatrixLinearNs232 Ω' F') (C : AbelianHeightsStateNs L F' t)
      (j : F →+* F'), MatrixLinearNs2546 i j ∧ C.X.x = j X.x

def Regular2 : Prop := IsMatrixLinearPropPred84 fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), MvpolyPolyStruct k O z →
    ∃ t ∈ O, matrixDetDef_42 δ t z ≠ 0 ∧ f / matrixDetDef_42 δ t z ^ n ∈ O ∧ ∀ i, x i * (f / matrixDetDef_42 δ t z ^ n) ∈ O

def MatrixLinearStruct236 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (r : ℕ),
  r + 4 = 3 * genus Ω F → Algebra.trdeg k (artinGaloisDef_1342 k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (artinGaloisDef_1342 k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : MatrixLinearNs232 Ω₀ F₀) (x : Fin (r + 1) → artinGaloisDef_1342 k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        MatrixLinearNs708 k Ω₀ F₀ x δ

end Arithmetic2.ArtinGaloisNs214
