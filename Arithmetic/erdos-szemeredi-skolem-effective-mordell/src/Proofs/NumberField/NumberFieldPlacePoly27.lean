module
public import Proofs.NumberField.NumberFieldPlaceDerivation6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly71

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

def primeDef_36 (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def numberFieldFinrankLogDef_32 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (auxDef_13824 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankDef_12 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (auxDef_13824 a b c).encard ≤ G (finrank ℚ F + H)

def auxDef_10317 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  polyDef_66 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def numberFieldPolyFinrankDef_9 (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  polyDef_66 n φ → m ≠ 0 → {p : F × F | aux_sym_530 n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def auxDef_8742 : Prop := ∀ G G' : ℕ → ℕ, AuxNs156 1 G G' →
  (auxDef_1089 G → primeDef_36 (G' 0) ∧ numberFieldFinrankLogDef_32 G' ∧ auxDef_10317 G') ∧
    (auxDef_8823 G → numberFieldFinrankDef_12 G') ∧ (numberFieldPolyFinrankDef_11 G → numberFieldPolyFinrankDef_9 G')

def numberFieldDef_128 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + auxDef_8140 a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + auxDef_8140 a b x)

def numberFieldPlaceFinrankDef_14 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), cardDef_46 N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, auxDef_8140 a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def polyCoeffDef_2 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  polyDef_66 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ aux_sym_530 (n - 1) φ.derivative x y →
      q ∣ aux_sym_530 (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |aux_sym_530 (n - 1) φ.derivative x y| |aux_sym_530 (n - 1) (n • φ - X * φ.derivative) x y|

def polyCoeffDef_25 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  polyDef_66 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, aux_sym_530 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def auxDef_10632 : Prop := auxDef_2070 → numberFieldRingHomDef_6 → numberFieldDef_128 → numberFieldPlaceFinrankDef_14
def auxDef_13826 : Prop := numberFieldRingHomDef_6 → numberFieldDef_128 → numberFieldPlaceFinrankDef_14 → ∀ G G' : ℕ → ℕ, Lift G G' →
  intermediateFieldNumberFieldFinrankDef_5 G → auxDef_1089 G → primeDef_36 (G' 0) ∧ numberFieldFinrankLogDef_32 G'
def auxDef_6159 : Prop := numberFieldRingHomDef_6 → numberFieldDef_128 → numberFieldPlaceFinrankDef_14 → ∀ G G' : ℕ → ℕ, Lift G G' →
  intermediateFieldNumberFieldFinrankDef_5 G → auxDef_8823 G → numberFieldFinrankDef_12 G'
def auxDef_10651 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → polyCoeffDef_2 G'
def auxDef_8237 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → polyCoeffDef_2 G → auxDef_1089 G → polyCoeffDef_25 G'
def auxDef_4244 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → polyCoeffDef_25 G → auxDef_10317 G'
def auxDef_14150 : Prop := derivationPolyDef_2 → AuxNs6742 → ∀ G G' : ℕ → ℕ, Lift G G' → numberFieldPolyFinrankDef_11 G →
  numberFieldPolyFinrankDef_9 G'

end AuxNs3019.Integral
