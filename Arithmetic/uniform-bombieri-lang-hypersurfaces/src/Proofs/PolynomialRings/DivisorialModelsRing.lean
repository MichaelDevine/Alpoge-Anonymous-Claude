module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def IsPolynomialRingsEqPred858 (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def IsMvpolyPolyValLtPred (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  SchemesCurvesSchemeNs O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, Bounded2 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def IsMvpolyPolyEqPred2 (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, IsMvpolyPolyValLtPred h O z i

def mvpolyPolyDef_778 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def IsDerivMvpolyPolyNeZeroPred (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ mvpolyPolyDef_778 z y W = 0 ∧ mvpolyPolyDef_778 z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def CoreArithmeticNs2844 (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, AlgOfSize g z (w l)) ∧ gen w = ⊤

def IsValLtPred (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  IsDivisorial ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, AlgOfSize g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def ConvexMeasureNs2232 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, CoreArithmeticNs2844 g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, AlgOfSize h z x)

def PolynomialRingsNs1742 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), SchemesCurvesSchemeNs O z → c ≠ 0 → Bounded2 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded2 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def PolynomialRingsNs76 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → IsMvpolyPolyValLtPred h O z i → AlgOfSize h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def WittSubspaceNs1140 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → IsMvpolyPolyValLtPred h O z i → AlgOfSize h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def PolynomialRingsNs920 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → SchemesCurvesSchemeNs O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, IsMvpolyPolyEqPred2 O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def PolynomialRingsNs1984 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → IsMvpolyPolyEqPred2 O z i → IsDivisorial ℚ n O

def PolynomialRingsStruct372 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → IsPolynomialRingsEqPred858 D z → IsMvpolyPolyEqPred2 O z i → ∀ x,
    CoreArithmeticNs144.IsValLePred10 O True (z i • D i) x ∧ ∀ j, j ≠ i → CoreArithmeticNs144.IsValLePred10 O False (D j) x

def PolynomialRingsNs22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → IsDerivMvpolyPolyNeZeroPred z y W → ∀ b,
    IsIntegral (ring z) b → mvpolyPolyDef_778 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def ArtinGaloisCoreNs2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → IsPolynomialRingsEqPred858 D z → IsMvpolyPolyEqPred2 O z i → IsDerivMvpolyPolyNeZeroPred z y W →
  z i ^ N / mvpolyPolyDef_778 z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def PolynomialRingsNs1184 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), IsPolynomialRingsEqPred858 D z →
  IsDerivMvpolyPolyNeZeroPred z y W → PolynomialRingsNs1488 g W →
    QuotOfSize (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      QuotOfSize (4 * g) (fun o : Option (Fin n) => o.elim y z) (mvpolyPolyDef_778 z y W.derivative)

def MatrixLinearNs2156 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (IsPolynomialRingsEqPred858 d u → ∀ i x, matrix_linear_eq_lem_128 d (Function.update u i x) = d i x) ∧ (matrix_linear_eq_lem_128 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, IsPolynomialRingsEqPred858 D u ∧ ∀ u', matrix_linear_eq_lem_128 d u' = matrix_linear_eq_lem_128 D u' * matrix_linear_eq_lem_128 d u)

variable (G : ℕ → ℕ)

def ArtinGaloisNs748 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), CoreArithmeticNs2844 g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize g z (z' l)) → CoreArithmeticNs2844 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize h z x → AlgOfSize (G h) z' x) ∧ (AlgOfSize h z' x → AlgOfSize (G h) z x)

def AbelianHeightsNs20 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), CoreArithmeticNs2844 g z →
  ∃ y W, IsDerivMvpolyPolyNeZeroPred z y W ∧ PolynomialRingsNs1488 (G g) W ∧ AlgOfSize (G g) z y

def IsValExistsPred72 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), CoreArithmeticNs2844 g z → IsPolynomialRingsEqPred858 D z → SchemesCurvesSchemeNs O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsValLtPred g z D O O'

def CoreArithmeticNs50 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), CoreArithmeticNs2844 g z → IsPolynomialRingsEqPred858 D z → SchemesCurvesSchemeNs O z → c ≠ 0 → AlgOfSize g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsValLtPred g z D O O'

def PolynomialRingsNs1320 : Prop := CoreArithmeticNs144.ArtinGaloisStruct72 → CoreArithmeticNs144.ArtinGaloisStruct676 → PolynomialRingsStruct372
def PolynomialRingsNs2116 : Prop := ConvexMeasureNs2232 → PolynomialRingsNs76 → WittSubspaceNs1140 → PolynomialRingsStruct372 → PolynomialRingsNs22 → ArtinGaloisCoreNs2
def PolynomialRingsNs720 : Prop := ConvexMeasureNs2232 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs748 G'
def PolynomialRingsNs626 : Prop := ConvexMeasureNs2232 → AbelianHeightsStruct214 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → Field.IsMvpolyPolyDerivExistsPred16 G →
  AbelianHeightsNs20 G'
def PolynomialRingsNs1064 : Prop := ConvexMeasureNs2232 → PolynomialRingsNs1742 → PolynomialRingsNs76 → WittSubspaceNs1140 → PolynomialRingsNs920 → PolynomialRingsNs1984 → ArtinGaloisCoreNs2 →
  PolynomialRingsNs1184 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → AbelianHeightsNs20 G → IsValExistsPred72 G'
def PolynomialRingsNs2064 : Prop := PolynomialRingsNs1742 → MatrixLinearNs2156 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs748 G → IsValExistsPred72 G →
  CoreArithmeticNs50 G'

end Arithmetic2.DivisorialModels
