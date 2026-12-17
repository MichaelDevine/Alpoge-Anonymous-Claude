module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

section Defs
variable {F : Type} [Field F] [NumberField F]

def auxDef_1922 (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def auxDef_13824 (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ auxDef_1922 a b c p.1}

def auxDef_8140 (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def aux_sym_530 {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def polyDef_66 {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def primeDef_44 : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def numberFieldDef_132 : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (auxDef_13824 a b c).encard ≤ N

def numberFieldFinrankLogDef_104 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (auxDef_13824 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankDef_74 : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (auxDef_13824 a b (c : F)).encard ≤ N

def polyCoeffDef_31 : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  polyDef_66 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def polyDef_8 : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], polyDef_66 n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def numberFieldPolyFinrankDef_31 : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), polyDef_66 n φ → m ≠ 0 → {p : F × F | aux_sym_530 n φ p.1 p.2 = m}.encard ≤ N

def auxDef_255 : Prop :=
  ((numberFieldFinrankFinsetDef_17 {1} fun C L => C * (1 + L)) → primeDef_44 ∧ polyCoeffDef_31 ∧ polyDef_8) ∧
  ((∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => C * (1 + L)) → numberFieldDef_132) ∧
  ((numberFieldFinrankFinsetDef_17 Set.univ fun C L => C * (1 + L)) → numberFieldFinrankLogDef_104) ∧
  ((∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => L + C) → numberFieldFinrankDef_74) ∧ (numberFieldPolyFinrankDef_62 → numberFieldPolyFinrankDef_31)

def derivationPolyDef_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    AuxNs699 k K ∧ AuxNs6188 (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def AuxNs6742 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → polyDef_66 n φ → AuxNs699 k K → AuxNs6188 (C (C m) * X ^ n - C φ) t y →
    2 ≤ aux_sym_2928 k K

def auxDef_2070 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      auxDef_4924 w 1 (3 * x) (μ ^ 2) ∧ auxDef_4924 w 3 (3 * a) (μ ^ 4) ∧ auxDef_4924 w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def numberFieldRingHomDef_6 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ auxDef_8140 a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + auxDef_8140 a b x) ∧
    (∀ u : F, u ≠ 0 → auxDef_8140 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = auxDef_8140 a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + auxDef_8140 a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), auxDef_8140 (f a) (f b) (f x) = auxDef_8140 a b x

def numberFieldPlaceFinrankDef_10 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, auxDef_8140 a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def polyCoeffDef_49 : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), polyDef_66 n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ aux_sym_530 (n - 1) φ.derivative x y →
      q ∣ aux_sym_530 (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |aux_sym_530 (n - 1) φ.derivative x y| |aux_sym_530 (n - 1) (n • φ - X * φ.derivative) x y|

def polyCoeffDef_56 : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  polyDef_66 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def auxDef_2231 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → AuxNs1765 → AuxNs6742
def auxDef_8121 : Prop := AuxNs96 → derivationPolyDef_2 → derivationDef_99 → auxDef_7069 → AuxNs296.numberFieldDef_66 → auxDef_2070 →
  numberFieldRingHomDef_6 → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → AuxStruct14 𝒟 err → numberFieldPlaceFinrankDef_10 𝒟 err
def numberFieldFinrankDef_16 : Prop := numberFieldRingHomDef_6 → AuxNs4628 → ∀ d, (numberFieldPlaceFinrankDef_10 {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (auxDef_13824 a b c).encard ≤ N
def auxDef_3793 : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (auxDef_13824 a b 1).encard ≤ N) → primeDef_44
def auxDef_703 : Prop := numberFieldRingHomDef_6 → (numberFieldPlaceFinrankDef_10 Set.univ fun C L => C * (1 + L)) → numberFieldFinrankLogDef_104
def auxDef_2372 : Prop := numberFieldRingHomDef_6 → AuxNs4628 → (∀ d, numberFieldPlaceFinrankDef_10 {d} fun C L => L + C) → numberFieldFinrankDef_74
def auxDef_4998 : Prop := AuxNs96 → derivationPolyDef_2 → derivationDef_99 → auxDef_7069 → AuxNs296.numberFieldDef_66 → polyCoeffDef_49 →
  (AuxStruct14 {1} fun C L => C * (1 + L)) → polyCoeffDef_56
def auxDef_9057 : Prop := polyCoeffDef_56 → polyCoeffDef_31 ∧ polyDef_8
def auxDef_2621 : Prop := derivationPolyDef_2 → AuxNs6742 → numberFieldPolyFinrankDef_62 → numberFieldPolyFinrankDef_31

end AuxNs3019.Integral
