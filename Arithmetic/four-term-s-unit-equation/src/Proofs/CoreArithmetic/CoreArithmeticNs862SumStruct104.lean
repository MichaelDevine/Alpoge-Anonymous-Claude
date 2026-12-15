import Proofs.WittSubspace.LevelSevenLam
import Proofs.CoreArithmetic.ArtinGaloisNs780AbelianHeightsStruct178

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

def SumStruct104 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), MatrixLinearNs232 ℂ L → genus ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  IsWittSubspaceExistsPred316 ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D)
def IsCoreArithmeticExistsPred140 (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := Place K v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, IsPolynomialRingsIffPred48 (S.w d g) = IsPolynomialRingsIffPred48 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def PolynomialRingsNs34 {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, Place K v → (∃ g ∈ B, IsPolynomialRingsIffPred48 (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    IsCoreArithmeticExistsPred140 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def IsMvpolyPolyIdealLtPred16 : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : CombinatoricsGraphNs340 D B T, PolynomialRingsNs34 C
def IsCoreArithmeticNeZeroPred28 (L Θ : Γ) : Prop := L ≠ 0 ∧ IsPolynomialRingsIffPred48 L = 0 ∧ Θ ≠ 0 ∧ IsPolynomialRingsIffPred48 Θ = 0 ∧ Θ < 1 ∧ One D S.polynomial_rings_lt_lem_158 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def IsFinrankEqPred22 (L Θ : Γ) : Prop := matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u = 1 → S.polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ^ 7 ≤ S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 * L ^ 7
def IsCoreArithmeticLePred266 (Θ : Γ) : Prop := submoduleDef_176 D S.polynomial_rings_lt_lem_158 u ≤ S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ∧ ∀ d, submoduleDef_176 D (S.w d) u ≤ S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2
def IsCoreArithmeticLePred18 (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [core_arithmetic_eq_lem_22340 (S.w d) u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)],
  IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.polynomial_rings_lt_lem_158 8 ^ 4 * Θ ^ 2
end

def IsMatrixLinearPropPred20 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    CoreArithmeticNs212 2 K F D → Γ → Prop) : Prop :=
  ConvexMeasureNs1758 fun {K F} _ _ _ D u => ∀ (S : CoreArithmeticNs212 2 K F D) L Θ, IsCoreArithmeticNeZeroPred28 u S L Θ → P u S Θ

def IsCoreArithmeticEqZeroPred36 : Prop := ConvexMeasureNs1758 fun {K F} _ _ _ D u => IsDerivNormExistsPred D → MatrixLinearNs232 K F → IsMvpolyPolyIdealLtPred16 D →
  IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ e = 8
def IsMatrixLinearLtPred60 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : MatrixLinearNs52 l D), A.ConvexMeasureNs1206 → IsDerivNormExistsPred D → IsMvpolyPolyIdealLtPred16 D
def IsCoreArithmeticEqPred2700 : Prop := ConvexMeasureNs16 fun p _ F _ _ D => p = 2 → IsDerivNormExistsPred D ∧ MatrixLinearNs232 (PadicAlgCl p) F ∧ IsMvpolyPolyIdealLtPred16 D
def IsNormIntegralExistsPred : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => ∀ x, LevelSeven.polynomial_rings_eq_lem_2 D (C.S x).polynomial_rings_lt_lem_158 u < LevelSeven.tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u →
  ∃ L Θ, ∀ y, IsCoreArithmeticNeZeroPred28 u (C.S y) L Θ ∧ IsFinrankEqPred22 u (C.S y) L Θ
def IsCoreArithmeticExistsPred402 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ => IsCoreArithmeticLePred266 u S Θ → (ConvexMeasureNs1152 u S → S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ IsPolynomialRingsIffPred48 Y = 0 ∧ Y < max (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
    matrixLinearDef_900 (max (wittSubspaceDef_750 D (S.w d) (S.δ d) b) Y) = matrixLinearDef_900 (max (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b) Y)
def IsCoreArithmeticMemPred58 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ => IsCoreArithmeticLePred266 u S Θ → IsWittSubspaceLePred160 u S Θ → ¬ ConvexMeasureNs1152 u S → ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
  wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u → ∀ d, wittSubspaceDef_750 D (S.w d) (S.δ d) b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u
def IsCoreArithmeticExistsPred312 : Prop := IsMatrixLinearPropPred20 fun {_ _} _ _ _ {D} u S Θ => IsCoreArithmeticLePred266 u S Θ → IsWittSubspaceLePred160 u S Θ → ConvexMeasureNs1152 u S →
  ∃ b ∈ [u, core_arithmetic_prop_lem_170 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ wittSubspaceDef_750 D (S.w d) (S.δ d) b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u
def IsCoreArithmeticNeZeroPred38 : Prop := IsMatrixLinearPropPred20 fun {K _} _ _ _ {D} u S _ => IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  IsCoreArithmeticExistsPred486 S q (wittSubspaceDef_4 D (S.δ d) u) d → ∀ b ∈ [core_arithmetic_eq_lem_22340 (S.w d) u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)],
    IsPolynomialRingsIffPred48 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b) ∧
    (8 ∣ IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1 * artinGaloisDef_970 D b ^ 8)) ∧
      0 ≤ IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1 * mvpolyPolyDef_1070 D (S.δ d) b ^ 8))) ∧ (IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) ≠ 0 →
    IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b ≠ 0 → IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b) = 0 → IsPolynomialRingsIffPred48 (S.w d (b 0 / b 1)) = 8 ∧
      IsWittSubspaceLtPred50 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def IsCoreArithmeticExistsPred202 : Prop := ConvexMeasureNs1758 fun {K _} _ _ _ D u => IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, IsAbsProdExistsPred2 D u ⊆ B →
  ∀ (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) L Θ, ¬ ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ ∧ IsCoreArithmeticLePred266 u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ IsCoreArithmeticLePred18 u (C.S x) Θ d
def CombinatoricsGraphNs30 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), MatrixLinearNs232 K F → IsDerivNormExistsPred D → (∀ i, u i ≠ 0) → u 0 = 1 →
  IsWittSubspaceExistsPred316 K u (fun _ e => 8 ∣ e) → Place K v → (∃ t, IsPolynomialRingsIffPred48 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), MatrixLinearNs232 K L ∧ genus K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ points_2 K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def IsMatrixLinearEqPred1012 : Prop := IsCoreArithmeticEqPred2424 → PolynomialRingsNs1300 → ConvexMeasureNs22 → IsMatrixLinearLtPred60
def IsCoreArithmeticEqPred738 : Prop := IsPrimeNormExistsPred4 → ArtinGaloisNs80 → IsArtinGaloisNePred4 → IsNormExistsPred92 → IsNormExistsPred86 → IsMatrixLinearLtPred60 → IsCoreArithmeticEqPred2700
def IsWittSubspaceEqPred340 : Prop := CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsNormIntegralExistsPred
def IsCoreArithmeticEqPred2766 : Prop := IsCoreArithmeticExistsPred402 → IsCoreArithmeticMemPred58 → IsCoreArithmeticExistsPred312 → IsCoreArithmeticNeZeroPred38 → IsCoreArithmeticExistsPred202
def IsCoreArithmeticEqPred1978 : Prop := CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsNormIntegralExistsPred → IsCoreArithmeticNeZeroPred38 → IsCoreArithmeticExistsPred202 → IsCoreArithmeticEqZeroPred36
def IsCoreArithmeticEqPred32 : Prop := IsInjNatDegEqPred → IsFinrankCoeffValExistsPred → IsCoreArithmeticEqPred2700 → IsCoreArithmeticEqZeroPred36 → CombinatoricsGraphNs30 → ArtinGaloisNs780.AbelianHeightsStruct178 → SumStruct104

end Arithmetic2.CoreArithmeticNs862
