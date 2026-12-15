import Proofs.CoreArithmetic.ArtinGaloisNs1284CoreArithmeticOne
import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1284
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

def IsAbsSumNeZeroPred : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def PrimeSpectrumValAbsStruct4 : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def ConvexMeasureNs1152 : Prop := ∃ i j, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a ∧ ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (a j / a i - algebraMap K F c) < 1
def ConvexMeasureNs48 : Prop := X ≠ 0 ∧ IsPolynomialRingsIffPred48 X = 0 ∧ IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := ConvexMeasureNs48 S a ζ X ∧ IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ = X ^ 2 ∧ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
  ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ IsPolynomialRingsIffPred48 X = 0 ∧ Full D S.polynomial_rings_lt_lem_158 S.δ0 a X ∧ ∀ d, Full D (S.w d) (S.δ d) a X
def IsArtinGaloisExistsPred454 (L : Γ) : Prop := sumDef_20 D S.polynomial_rings_lt_lem_158 a = L ∧ (∀ d, sumDef_20 D (S.w d) a = L) ∧
  (S.polynomial_rings_lt_lem_158 (a 0) = S.polynomial_rings_lt_lem_158 (a 1) → S.polynomial_rings_lt_lem_158 (a 2) = S.polynomial_rings_lt_lem_158 (a 3) →
    ∃ κ : K, S.polynomial_rings_lt_lem_158 (lam D a - algebraMap K F κ) < S.polynomial_rings_lt_lem_158 (algebraMap K F κ))
def IsArtinGaloisLtPred44 (d : S.Dir) : Prop := MatrixLinearExpansionNs (S.w d) a ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) a) < 0
def IsArtinGaloisNePred2 (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, Place K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = norm_le_lem u a
end

def CoreArithmeticNs186 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    CoreArithmeticNs212 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → CoreArithmeticOneNs D a → P S a (algebraMap K F z) X

def MatrixLinearNs100 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → ConvexMeasureNs14 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * norm_le_lem w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def IsWittSubspaceEqPred : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ _ => IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ ≠ 0 ∧ ∀ d,
  IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ ≠ 0 ∧ matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ) ∧
  ∀ i, (∃ s, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ (i, s))) → ∃ s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → ConvexMeasureNs14 2 w δ →
  ζ ^ 8 = -1 → CoreArithmeticOneNs D a → ∀ q, CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q) ∧ (CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) →
    IsCoreArithmeticExistsPred278 D w δ a ζ = IsCoreArithmeticLtPred20 D w δ (complex_analytic_eq_lem_4 a ζ q) ∧ matrix_linear_eq_lem_166 D w δ a ζ = IsCoreArithmeticLePred184 D w δ (complex_analytic_eq_lem_4 a ζ q) ∧
    ∀ q', CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q') → q'.1 = q.1)
def IsArtinGaloisEqPred1328 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ X => ConvexMeasureNs48 S a ζ X → ∀ d,
  matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ) (S.polynomial_rings_lt_lem_158 2 * X)) = matrixLinearDef_900 (max (matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ) (S.polynomial_rings_lt_lem_158 2 * X))
def IsArtinGaloisLePred146 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ X => ConvexMeasureNs48 S a ζ X → S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ →
  (∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ) →
  ¬ ConvexMeasureNs1152 S a ∧ ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ
def IsWittSubspaceLePred176 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, ArtinGaloisStruct12 D a ⊆ B → S.WittSubspaceNs64 B d →
  0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ ArtinGaloisStruct12 D a, IsPolynomialRingsIffPred48 (S.w d g) = 0
def IsWittSubspaceNeZeroPred48 : Prop := CoreArithmeticNs186 fun {K _} _ _ _ {D} S a ζ _ => IsArtinGaloisNePred2 K a → ∀ d n, 0 ≤ n →
  S.PolynomialRingsNs84 (sum_eq_lem_2612 D (S.δ d) a ζ) n d → 0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) a) ∧ ∀ q, IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ q)) = 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a ζ q)) ∧
    0 ≤ IsPolynomialRingsIffPred48 (absDef (S.w d) (complex_analytic_eq_lem_4 a ζ q))
def IsWittSubspaceIffPred4 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → CoreArithmeticOneNs D a →
  (∀ g ∈ sum_eq_lem_2612 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => IsCoreArithmeticExistsPred278 D v δ a ζ, fun v => matrix_linear_eq_lem_166 D v δ a ζ, fun v => tensor_liouville_eq_lem D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ sum_eq_lem_2612 D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) ↔ CombinatoricsGraphNs72 D w' δ (complex_analytic_eq_lem_4 a ζ q)) ∧ (MatrixLinearExpansionNs w (complex_analytic_eq_lem_4 a ζ q) ↔ MatrixLinearExpansionNs w' (complex_analytic_eq_lem_4 a ζ q)) ∧
    ∀ f ∈ ({fun v => IsCoreArithmeticEqPred v (complex_analytic_eq_lem_4 a ζ q), fun v => matrix_linear_eq_of_mvpoly_poly_lem_4 v (complex_analytic_eq_lem_4 a ζ q), fun v => polynomial_rings_eq_lem_2 D v (complex_analytic_eq_lem_4 a ζ q),
      fun v => absDef v (complex_analytic_eq_lem_4 a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ IsPolynomialRingsLePred30 20 (complex_analytic_eq_lem_98 D δ a ζ), f w = w g ∧ f w' = w' g
def IdealPrimeStruct48 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ X →
  ∀ d, CoreArithmeticNs96 D (S.w d) (S.δ d) a ζ X
def IsArtinGaloisEqPred942 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem ζ i a) X → Flat S (lin_indep_exists_lem ζ i a) X
def IsArtinGaloisEqZeroPred2 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem ζ i a) X → ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem ζ i a) X → ¬ ConvexMeasureNs1152 S a ∧
  (∀ d, ¬ Full D (S.w d) (S.δ d) (lin_indep_exists_lem ζ i a) X) ∧
  ((∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem ζ i a) * tensor_liouville_eq_lem D (S.w d) a)) →
    ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem ζ i a) * tensor_liouville_eq_lem D (S.w d) a) = 0)
def IsArtinGaloisLePred188 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, sumDef_20 D (S.w d) a ≤ sumDef_20 D S.polynomial_rings_lt_lem_158 a) → IsArtinGaloisExistsPred454 S a (sumDef_20 D S.polynomial_rings_lt_lem_158 a)
def ArtinGaloisDegreeNs : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → IsArtinGaloisExistsPred454 S a L →
  (MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a) < X ∨ ∀ d, S.w d (card_iff_lem_12 D a) = X) ∧
  (X < S.polynomial_rings_lt_lem_158 2 * L ^ 2 → matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = 1 → MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a ∧ (ConvexMeasureNs1152 S a → S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a) < X ∧
    (∃ d, IsCoreArithmeticEqPred (S.w d) a < 1) ∧ ∃ d, IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 a) < 1))
def IsCoreArithmeticExistsPred20 : Prop := CoreArithmeticNs186 fun S a _ X => ∀ L, Flat S a X → IsArtinGaloisExistsPred454 S a L →
  Flat S (core_arithmetic_prop_lem_170 a) X ∧ IsArtinGaloisExistsPred454 S (core_arithmetic_prop_lem_170 a) L
def ArtinGaloisStruct442 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → IsArtinGaloisExistsPred454 S a L → IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1 →
  ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a → MatrixLinearExpansionNs (S.w d0) a → X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2 ∧
  ((∃ d, IsArtinGaloisLtPred44 S a d ∧ S.w d (card_iff_lem_12 D a) = X) ∨
    (∃ d d', d ≠ d' ∧ IsArtinGaloisLtPred44 S a d ∧ IsArtinGaloisLtPred44 S a d') ∧ ∀ d, IsPolynomialRingsIffPred48 (absDef (S.w d) a) = 0)
def CoreArithmeticStruct4 : Prop := CoreArithmeticNs186 fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → IsArtinGaloisExistsPred454 S a L →
  X < S.polynomial_rings_lt_lem_158 2 * L ^ 2 → matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = 1 → TensorRestricts S d1 → 0 < IsPolynomialRingsIffPred48 (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → IsPolynomialRingsIffPred48 (S.w d (a 1 / a 3)) = 0) → (∀ d, polynomial_rings_eq_lem_2 D (S.w d) a ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a) →
  absDef S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 16 ∧ (IsPolynomialRingsIffPred48 (absDef (S.w d1) a) ≤ 2 * IsPolynomialRingsIffPred48 (S.w d1 (a 1 / a 3)) ∨
    IsPolynomialRingsIffPred48 (absDef (S.w d2) a) ≤ 2 * IsPolynomialRingsIffPred48 (S.w d1 (a 1 / a 3)))
def CoreArithmeticNs862 : Prop := CoreArithmeticNs186 fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.polynomial_rings_lt_lem_158 (A ^ 8 - 1) = S.polynomial_rings_lt_lem_158 8 → (∀ d, d ≠ d1 → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ IsPolynomialRingsIffPred48 (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ IsPolynomialRingsIffPred48 (S.w d2 (A ^ 8 - 1)) → False
def IsPadicValExistsPred {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := Place K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def CoreArithmeticNs62 : Prop := CoreArithmeticNs186 fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → IsPadicValExistsPred D a u →
  CoreArithmeticNs2162 2 K (sum_eq_lem_2612 D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ CoreArithmeticNs96 D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, Full D (S.w d) (S.δ d) (lin_indep_exists_lem ζ i a) X → X < S.w d 2 * sumDef_20 D (S.w d) (lin_indep_exists_lem ζ i a) ^ 2

def IsWittSubspacePropPred38 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → CoreArithmeticNs212 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)),
    z ^ 8 = -1 → CoreArithmeticOneNs D a → IsArtinGaloisNePred2 K a → ArtinGaloisStruct12 D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def IsArtinGaloisExistsPred340 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D _} S a ζ => (∃ x, ConvexMeasureNs1152 (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, IsCoreArithmeticExistsPred278 D (S x).polynomial_rings_lt_lem_158 (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def CoreArithmeticNs3244 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, CoreArithmeticNs96 D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (lin_indep_exists_lem ζ i a) X ∧ IsArtinGaloisExistsPred454 (S x) (lin_indep_exists_lem ζ i a) L)
def ConvexMeasureNs8 : Prop := IsWittSubspacePropPred38 fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (lin_indep_exists_lem ζ i a) X ∧ IsArtinGaloisExistsPred454 (S x) (lin_indep_exists_lem ζ i a) L) →
  ∀ x, (S x).polynomial_rings_lt_lem_158 2 * L ^ 2 ≤ X
def MatrixLinearNs758 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), IsDerivNormExistsPred D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, mvpoly_poly_coeff_ne_zero_lem D a i j ≠ 0) →
  (∀ i j, i ≠ j → mvpoly_poly_coeff_ne_zero_lem D a i j ≠ 0) ∧ IsArtinGaloisNePred2 K a ∧ ∀ u, Place K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def ArtinGaloisStruct166 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), MatrixLinearNs232 k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), IsDerivNormExistsPred D ∧ Place k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def Local2 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), IsDerivNormExistsPred D → CombinatoricsGraphNs42 2 D → CoreArithmeticOneNs D a → ¬ IsPadicValExistsPred D a u

def CoreArithmeticNs228 (P : Prop) : Prop := MatrixLinearNs100 → Choice → IsWittSubspaceEqPred → P
def IsArtinGaloisEqPred1846 : Prop := IsWittSubspaceEqPred → IsArtinGaloisEqPred1328 → IsArtinGaloisLePred146 → IsWittSubspaceLePred176 → IsWittSubspaceNeZeroPred48 → IsWittSubspaceIffPred4 → IsArtinGaloisExistsPred340
def IsWittSubspaceEqPred1130 : Prop := Choice → IsWittSubspaceEqPred → IsWittSubspaceLePred176 → IsWittSubspaceNeZeroPred48 → IsWittSubspaceIffPred4 → IsArtinGaloisExistsPred340 → IdealPrimeStruct48 → IsArtinGaloisEqPred942 →
  IsArtinGaloisEqZeroPred2 → IsArtinGaloisLePred188 → CoreArithmeticNs3244
def IsArtinGaloisEqPred1488 : Prop := Choice → IsWittSubspaceLePred176 → IsWittSubspaceNeZeroPred48 → IsWittSubspaceIffPred4 → IsArtinGaloisExistsPred340 → ArtinGaloisDegreeNs → IsCoreArithmeticExistsPred20 → ArtinGaloisStruct442 → CoreArithmeticStruct4 → CoreArithmeticNs862 → ConvexMeasureNs8
def IsCoreArithmeticEqPred126 : Prop := MatrixLinearNs758 → CoreArithmeticNs3244 → ConvexMeasureNs8 → CoreArithmeticNs62 → Local2
def IsArtinGaloisEqPred150 : Prop := CoreArithmeticNs2430 → ConvexMeasureNs70 → IsNcardAbsExistsPred30 → MatrixLinearNs758 → ArtinGaloisStruct166 → Local2 → IsAbsSumNeZeroPred
def IsArtinGaloisEqPred618 : Prop := MatrixLinearNs100 → Choice
def IsWittSubspaceEqPred772 : Prop := MatrixLinearNs100 → Choice → IsWittSubspaceEqPred
def IsArtinGaloisEqPred1282 : Prop := IsAbsSumNeZeroPred → PrimeSpectrumValAbsStruct4

theorem artin_galois_prop_lem_724 (e1 : CoreArithmeticNs2430) (e2 : ConvexMeasureNs70) (matrix_linear_eq_lem_9940 : IsNcardAbsExistsPred30) (r : MatrixLinearNs100) (c : IsArtinGaloisEqPred618)
    (t : IsWittSubspaceEqPred772) (h1 : CoreArithmeticNs228 IsArtinGaloisEqPred1328) (h2 : CoreArithmeticNs228 IsArtinGaloisLePred146) (h3 : IsWittSubspaceLePred176) (h4 : IsWittSubspaceNeZeroPred48) (h5 : IsWittSubspaceIffPred4)
    (core_arithmetic_eq_lem_23628 : CoreArithmeticNs228 IdealPrimeStruct48) (h7 : CoreArithmeticNs228 IsArtinGaloisEqPred942) (h_dvd_hyp_98 : CoreArithmeticNs228 IsArtinGaloisEqZeroPred2) (h_eq_hyp_32 : CoreArithmeticNs228 IsArtinGaloisLePred188) (h_step_hyp_48100 : CoreArithmeticNs228 ArtinGaloisDegreeNs)
    (h_norm_lt_hyp_10 : IsCoreArithmeticExistsPred20) (h_step_hyp_13094 : CoreArithmeticNs228 ArtinGaloisStruct442) (h12 : CoreArithmeticNs228 CoreArithmeticStruct4) (h13 : CoreArithmeticNs862) (h_step_hyp_27294 : CoreArithmeticNs228 CoreArithmeticNs62) (g1 : IsArtinGaloisEqPred1846) (g2 : IsWittSubspaceEqPred1130)
    (coreArithmeticDef_2204 : IsArtinGaloisEqPred1488) (artin_galois_eq_lem_10278 : MatrixLinearNs758) (artin_galois_eq_lem_1364 : ArtinGaloisStruct166) (artin_galois_eq_lem_4184 : IsCoreArithmeticEqPred126) (matrix_linear_eq_lem_266 : IsArtinGaloisEqPred150) : IsAbsSumNeZeroPred :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  matrix_linear_eq_lem_266 e1 e2 matrix_linear_eq_lem_9940 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 (artin_galois_eq_lem_4184 artin_galois_eq_lem_10278 (g2 c t h3 h4 h5 e (core_arithmetic_eq_lem_23628 r c t) (h7 r c t) (h_dvd_hyp_98 r c t) (h_eq_hyp_32 r c t))
    (coreArithmeticDef_2204 c h3 h4 h5 e (h_step_hyp_48100 r c t) h_norm_lt_hyp_10 (h_step_hyp_13094 r c t) (h12 r c t) h13) (h_step_hyp_27294 r c t))

end Arithmetic2.ArtinGaloisNs1284
