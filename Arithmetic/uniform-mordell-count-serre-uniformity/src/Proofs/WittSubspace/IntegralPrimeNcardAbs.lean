module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem
public import Proofs.ArtinGalois.CurvesFinrankNcardStruct2

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

def IsPrimeNcardAbsNeZeroPred (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def DiscrFinrankLogStruct10 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (absDef_568 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def FinrankNcardStruct (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (absDef_568 a b c).encard ≤ G (finrank ℚ F + H)

def IsCoprimeNcardCoeffLePred (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def IsFinrankNcardAbsNeZeroPred (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  IsNatDegEqPred n φ → m ≠ 0 → {p : F × F | mvpolyPolyDef_66 n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def IsWittSubspaceEqPred988 : Prop := ∀ G G' : ℕ → ℕ, CoreArithmeticNs78 1 G G' →
  (IsWittSubspaceEqPred96 G → IsPrimeNcardAbsNeZeroPred (G' 0) ∧ DiscrFinrankLogStruct10 G' ∧ IsCoprimeNcardCoeffLePred G') ∧
    (IsWittSubspaceLePred134 G → FinrankNcardStruct G') ∧ (IsFinrankNcardAbsEqZeroPred G → IsFinrankNcardAbsNeZeroPred G')

def WittSubspaceStruct194 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + logHeightFinrankDef_6 a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + logHeightFinrankDef_6 a b x)

def IsFinPlaceFinrankNcardExistsPred : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), IsMvpolyPolyCardNeZeroPred2 N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, logHeightFinrankDef_6 a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def IsDerivCoprimeCoeffExistsPred (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ mvpolyPolyDef_66 (n - 1) φ.derivative x y →
      q ∣ mvpolyPolyDef_66 (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |mvpolyPolyDef_66 (n - 1) φ.derivative x y| |mvpolyPolyDef_66 (n - 1) (n • φ - X * φ.derivative) x y|

def IsCoprimeNcardCoeffExistsPred (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def IsWittSubspaceEqPred1206 : Prop := WittSubspaceStruct40 → IsWittSubspaceExistsPred60 → WittSubspaceStruct194 → IsFinPlaceFinrankNcardExistsPred
def IsWittSubspaceEqPred1556 : Prop := IsWittSubspaceExistsPred60 → WittSubspaceStruct194 → IsFinPlaceFinrankNcardExistsPred → ∀ G G' : ℕ → ℕ, Lift G G' →
  DiscrFinrankLogStruct6 G → IsWittSubspaceEqPred96 G → IsPrimeNcardAbsNeZeroPred (G' 0) ∧ DiscrFinrankLogStruct10 G'
def IsWittSubspaceEqPred720 : Prop := IsWittSubspaceExistsPred60 → WittSubspaceStruct194 → IsFinPlaceFinrankNcardExistsPred → ∀ G G' : ℕ → ℕ, Lift G G' →
  DiscrFinrankLogStruct6 G → IsWittSubspaceLePred134 G → FinrankNcardStruct G'
def IsWittSubspaceEqPred1208 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → IsDerivCoprimeCoeffExistsPred G'
def IsWittSubspaceEqPred924 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → IsDerivCoprimeCoeffExistsPred G → IsWittSubspaceEqPred96 G → IsCoprimeNcardCoeffExistsPred G'
def IsWittSubspaceEqPred498 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → IsCoprimeNcardCoeffExistsPred G → IsCoprimeNcardCoeffLePred G'
def IsWittSubspaceEqPred1584 : Prop := NatDegStruct24 → MatrixLinearNs2858 → ∀ G G' : ℕ → ℕ, Lift G G' → IsFinrankNcardAbsEqZeroPred G →
  IsFinrankNcardAbsNeZeroPred G'

end Corollaries.Integral
