module
public import Proofs.WittSubspace.CurvesDefsBase

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

section Defs
variable {F : Type} [Field F] [NumberField F]

def IsArtinGaloisMemPred8 (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def absDef_568 (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ IsArtinGaloisMemPred8 a b c p.1}

def logHeightFinrankDef_6 (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def mvpolyPolyDef_66 {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def IsNatDegEqPred {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def IsPrimeNcardAbsExistsPred2 : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def NcardStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (absDef_568 a b c).encard ≤ N

def IsDiscrFinrankLogExistsPred34 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (absDef_568 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def IsFinrankNcardExistsPred6 : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (absDef_568 a b (c : F)).encard ≤ N

def IsCoprimeNcardCoeffExistsPred2 : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def IsCoprimeNcardAbsExistsPred : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def IsFinrankNcardAbsExistsPred : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), IsNatDegEqPred n φ → m ≠ 0 → {p : F × F | mvpolyPolyDef_66 n φ p.1 p.2 = m}.encard ≤ N

def IsComputableEqPred : Prop :=
  ((IsLogHeightDiscrFinrankExistsPred12 {1} fun C L => C * (1 + L)) → IsPrimeNcardAbsExistsPred2 ∧ IsCoprimeNcardCoeffExistsPred2 ∧ IsCoprimeNcardAbsExistsPred) ∧
  ((∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => C * (1 + L)) → NcardStruct6) ∧
  ((IsLogHeightDiscrFinrankExistsPred12 Set.univ fun C L => C * (1 + L)) → IsDiscrFinrankLogExistsPred34) ∧
  ((∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C) → IsFinrankNcardExistsPred6) ∧ (IsFinrankNcardAbsExistsPred4 → IsFinrankNcardAbsExistsPred)

def NatDegStruct24 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    MatrixLinearNs232 k K ∧ IsModel (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def MatrixLinearNs2858 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → IsNatDegEqPred n φ → MatrixLinearNs232 k K → IsModel (C (C m) * X ^ n - C φ) t y →
    2 ≤ genus k K

def WittSubspaceStruct40 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      IsInfPlaceFinPlaceLePred w 1 (3 * x) (μ ^ 2) ∧ IsInfPlaceFinPlaceLePred w 3 (3 * a) (μ ^ 4) ∧ IsInfPlaceFinPlaceLePred w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def IsWittSubspaceExistsPred60 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ logHeightFinrankDef_6 a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + logHeightFinrankDef_6 a b x) ∧
    (∀ u : F, u ≠ 0 → logHeightFinrankDef_6 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = logHeightFinrankDef_6 a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + logHeightFinrankDef_6 a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), logHeightFinrankDef_6 (f a) (f b) (f x) = logHeightFinrankDef_6 a b x

def IsFinPlaceDiscrFinrankExistsPred (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, logHeightFinrankDef_6 a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def IsDerivCoprimeCoeffExistsPred2 : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ mvpolyPolyDef_66 (n - 1) φ.derivative x y →
      q ∣ mvpolyPolyDef_66 (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |mvpolyPolyDef_66 (n - 1) φ.derivative x y| |mvpolyPolyDef_66 (n - 1) (n • φ - X * φ.derivative) x y|

def IsCoprimeNcardCoeffExistsPred4 : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  IsNatDegEqPred n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def IsWittSubspaceEqPred248 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → WittSubspaceNs276 → MatrixLinearNs2858
def IsMonoLePred2 : Prop := CoreArithmeticNs48 → NatDegStruct24 → MatrixLinearStruct262 → IsMvpolyPolyLogHeightExistsPred22 → ArtinGaloisNs60.SumStruct46 → WittSubspaceStruct40 →
  IsWittSubspaceExistsPred60 → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants 𝒟 err → IsFinPlaceDiscrFinrankExistsPred 𝒟 err
def IsFinrankNcardExistsPred : Prop := IsWittSubspaceExistsPred60 → ArtinGaloisNs2138 → ∀ d, (IsFinPlaceDiscrFinrankExistsPred {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (absDef_568 a b c).encard ≤ N
def IsNcardExistsPred12 : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (absDef_568 a b 1).encard ≤ N) → IsPrimeNcardAbsExistsPred2
def IsWittSubspaceEqPred52 : Prop := IsWittSubspaceExistsPred60 → (IsFinPlaceDiscrFinrankExistsPred Set.univ fun C L => C * (1 + L)) → IsDiscrFinrankLogExistsPred34
def IsWittSubspaceEqPred274 : Prop := IsWittSubspaceExistsPred60 → ArtinGaloisNs2138 → (∀ d, IsFinPlaceDiscrFinrankExistsPred {d} fun C L => L + C) → IsFinrankNcardExistsPred6
def IsWittSubspaceEqPred596 : Prop := CoreArithmeticNs48 → NatDegStruct24 → MatrixLinearStruct262 → IsMvpolyPolyLogHeightExistsPred22 → ArtinGaloisNs60.SumStruct46 → IsDerivCoprimeCoeffExistsPred2 →
  (TowerConstants {1} fun C L => C * (1 + L)) → IsCoprimeNcardCoeffExistsPred4
def IsArtinGaloisEqPred1394 : Prop := IsCoprimeNcardCoeffExistsPred4 → IsCoprimeNcardCoeffExistsPred2 ∧ IsCoprimeNcardAbsExistsPred
def IsWittSubspaceEqPred298 : Prop := NatDegStruct24 → MatrixLinearNs2858 → IsFinrankNcardAbsExistsPred4 → IsFinrankNcardAbsExistsPred

end Corollaries.Integral
