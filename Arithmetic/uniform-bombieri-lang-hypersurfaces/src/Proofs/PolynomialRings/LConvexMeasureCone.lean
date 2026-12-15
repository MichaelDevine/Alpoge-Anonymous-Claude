import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs2890.L
open MvPolynomial
open PolynomialRingsNs

section
variable {k : Type} [Field k] {N : ℕ}
def ConvexMeasureConeNs2 (f : PolynomialRingsNs.ArtinGaloisNs82 k N) (q : MatrixLinearNs2040 k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def MatrixLinearNs92 (f : PolynomialRingsNs.ArtinGaloisNs82 k N) (q : MatrixLinearNs2040 k N) : Prop := Prime q ∧ PolynomialRingsNs232 q ∧ ∃ l, 0 < l ∧ ConvexMeasureConeNs2 (f.pow l) q
def CoreArithmeticNs6 (f : PolynomialRingsNs.ArtinGaloisNs82 k N) : Prop := ∃ q q', MatrixLinearNs92 f q ∧ MatrixLinearNs92 f q' ∧ ¬ Associated q q'
def matrix_linear_prop_of_mvpoly_poly_lem_16 (n : Fin (N + 1) → k) : MatrixLinearNs2040 k N := ∑ i, C (n i) * X i
def matrix_linear_eq_of_mvpoly_poly_lem_274 (v : Fin (N + 1) → k) (q : MatrixLinearNs2040 k N) : MatrixLinearNs2040 k N := ∑ i, C (v i) * pderiv i q
def IsPolynomialRingsEqZeroPred14 (A B D : MatrixLinearNs2040 k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := MatrixLinearNs2040 ArtinGaloisStruct462 N
abbrev CoreArithmeticNs2062 (N : ℕ) := PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N

def IsPrimeIffPred10 : Prop := ∀ N (f : CoreArithmeticNs2062 N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def NcardNormAbsStruct : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → ArtinGaloisStruct462, n ≠ 0 → Prime (matrix_linear_prop_of_mvpoly_poly_lem_16 n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (matrix_linear_prop_of_mvpoly_poly_lem_16 n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : ArtinGaloisStruct462, eval (a • p + b • s) A = 0) → matrix_linear_prop_of_mvpoly_poly_lem_16 n ∣ A
def IsIdealTotDegLtPred : Prop := ∀ (A B D u : P 2) (n : ℕ), PolynomialRingsNs232 A → PolynomialRingsNs232 B → PolynomialRingsNs232 D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → IsPolynomialRingsEqZeroPred14 A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def IsPolynomialRingsEqPred1388 : Prop := NcardNormAbsStruct → IsIdealTotDegLtPred
def MvpolyPolyMatrixStruct36 : Prop := ∀ N (f : CoreArithmeticNs2062 N), 2 ≤ f.d → (∀ q, Prime q → ConvexMeasureConeNs2 f q → q ^ (f.d - 1) ∣ f.matrix_linear_eq_lem_128) ∧
  (∀ q l n, ConvexMeasureConeNs2 (f.pow l) q → ConvexMeasureConeNs2 (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, MatrixLinearNs92 f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def IsPolynomialRingsEqPred446 : Prop := IsPrimeIffPred10 → MvpolyPolyMatrixStruct36
def IsMvpolyPolyTotDegExistsPred32 : Prop := ∀ N (f : CoreArithmeticNs2062 N) (M q : P N), PolynomialRingsNs232 M → ConvexMeasureConeNs2 f M → Prime q → q ∣ M → MatrixLinearNs92 f q
def IsPolynomialRingsEqPred552 : Prop := IsPrimeIffPred10 → IsMvpolyPolyTotDegExistsPred32
def IsPrimeLePred42 : Prop := ∀ (f : CoreArithmeticNs2062 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ ConvexMeasureConeNs2 f q
def IsPolynomialRingsEqPred906 : Prop := NcardNormAbsStruct → IsIdealTotDegLtPred → IsPrimeLePred42
def IsMvpolyPolyDerivIffPred2 : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → ArtinGaloisStruct462, v ≠ 0 ∧ n ≠ 0 ∧ matrix_linear_prop_of_mvpoly_poly_lem_16 n ∣ matrix_linear_eq_of_mvpoly_poly_lem_274 v q ∧
  IsPolynomialRingsEqZeroPred14 (matrix_linear_prop_of_mvpoly_poly_lem_16 n) (matrix_linear_eq_of_mvpoly_poly_lem_274 w q) q
def IsPolynomialRingsEqPred252 : Prop := NcardNormAbsStruct → IsMvpolyPolyDerivIffPred2
def IsPrimeLePred62 : Prop := ∀ (f : CoreArithmeticNs2062 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ ConvexMeasureConeNs2 f q
def IsPolynomialRingsEqPred1442 : Prop := IsPrimeIffPred10 → NcardNormAbsStruct → IsIdealTotDegLtPred → MvpolyPolyMatrixStruct36 → IsMvpolyPolyDerivIffPred2 → IsPrimeLePred62
def MvpolyPolyCoeffStruct42 : Prop := ∀ (σ R : Type) [CommRing R] [Algebra ArtinGaloisStruct462 R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ ArtinGaloisStruct462)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def IsPrimeInjExistsPred : Prop := ∀ (f f' : CoreArithmeticNs2062 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def IsPolynomialRingsEqPred1186 : Prop := NcardNormAbsStruct → MvpolyPolyCoeffStruct42 → IsPrimeInjExistsPred
def IsPolynomialRingsNeZeroPred12 : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → IsArtinGaloisExistsPred242 k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ PolynomialRingsNs232 M ∧ PolynomialRingsNs232 M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → PolynomialRingsChainNs4 γ)
def IsPolynomialRingsEqPred376 : Prop := NcardNormAbsStruct → IsPolynomialRingsNeZeroPred12 → IsArtinGaloisEqPred1970
def IsPolynomialRingsLePred174 : Prop := ∀ (f f' : CoreArithmeticNs2062 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → IsArtinGaloisExistsPred242 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → PolynomialRingsChainNs4 γ ∨ CoreArithmeticNs6 f ∨ CoreArithmeticNs6 f'
def IsPolynomialRingsEqPred248 : Prop := IsPrimeIffPred10 → MvpolyPolyMatrixStruct36 → IsMvpolyPolyTotDegExistsPred32 → IsPrimeLePred42 → IsPrimeLePred62 → IsPrimeInjExistsPred → IsPolynomialRingsNeZeroPred12 → IsPolynomialRingsLePred174
def IsFinrankExistsPred154 : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ) (σ : K →+* ArtinGaloisStruct462) (g : CoreArithmeticNs2062 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → CoreArithmeticNs6 g → ¬ GeneralPosition (c * Module.finrank ℚ K ^ 4) {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x}
def IsPolynomialRingsEqPred712 : Prop := MvpolyPolyMatrixStruct36 → IsPrimeLePred42 → IsPrimeLePred62 → IsFinrankExistsPred154
def IsPolynomialRingsEqPred932 : Prop := IsPolynomialRingsLePred174 → IsFinrankExistsPred154 → SumStruct4

end ArtinGaloisNs2890.L
