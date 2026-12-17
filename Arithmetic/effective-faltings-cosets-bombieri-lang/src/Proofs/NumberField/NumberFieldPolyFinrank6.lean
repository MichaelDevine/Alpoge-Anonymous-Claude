module
public import Proofs.NumberField.NumberFieldPolyFinrank3
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_2452 : Prop := auxDef_122 → polyDef_44

def auxDef_5506 : Prop := auxDef_2601 → auxDef_11699

def numberFieldDef_127 : Prop := ∀ (F : Type) [Field F] [NumberField F], numberFieldDef_136 F → numberFieldPolyDef_4 F

def auxDef_9960 : Prop := polyDef_44 → auxDef_917

def numberFieldDef_147 (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (finrankIdealLogDef_6 y + B)

def numberFieldPolyDef_15 (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), numberFieldDef_147 F δ B → numberFieldDef_225 F f ε (B + C)

def polyDef_138 : Prop := ∀ f : ℚ[X], f.Separable → numberFieldPolyDef_15 f

def sumDef_48 {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def aux_sym_3658 (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def numberFieldLogDef_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → numberFieldDef_147 F δ B → -log 2 ≤ B

def numberFieldDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → sumDef_48 y ≤ ht y

def numberFieldPolyAevalDef_2 : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def numberFieldFinrankIdealDef_33 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def numberFieldPolyLogDef_5 : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → numberFieldDef_225 F f ε B → numberFieldDef_225 F g ε (B + C)

def polyFinsetCardDef_11 : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def polyFinsetProdDef_18 : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → numberFieldPolyDef_15 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def polyComplexAevalDef_7 : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def polyDef_104 : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    numberFieldPolyDef_15 g → numberFieldPolyDef_15 G

def polyFinsetProdDef_11 : Prop :=
  ∀ f : ℚ[X], f.Separable → aux_sym_3658 f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def polyDef_35 : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < aux_sym_3658 f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    aux_sym_3658 g < aux_sym_3658 f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def auxDef_8105 : Prop :=
  numberFieldDef_15 → numberFieldPolyAevalDef_2 → numberFieldFinrankIdealDef_33 → numberFieldLogDef_28 → polyFinsetCardDef_11 → polyFinsetProdDef_18

def auxDef_11219 : Prop := numberFieldDef_15 → numberFieldPolyAevalDef_2 → numberFieldFinrankIdealDef_33 → numberFieldPolyLogDef_5

def auxDef_13597 : Prop :=
  numberFieldDef_15 → numberFieldPolyAevalDef_2 → numberFieldFinrankIdealDef_33 → numberFieldLogDef_28 → polyDef_104

def auxDef_9985 : Prop := polyComplexAevalDef_7 → polyDef_35

def auxDef_4885 : Prop :=
  numberFieldLogDef_28 → numberFieldPolyLogDef_5 → polyFinsetProdDef_18 → polyDef_104 → polyFinsetProdDef_11 → polyDef_35 → polyDef_138

def auxDef_13908 : Prop := polyDef_138 → auxDef_2452

def auxDef_468 : Prop := polyDef_138 → auxDef_5506

def auxDef_10918 : Prop := polyDef_138 → numberFieldDef_127

def primeDef_135 (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def aux_sym_4087 (m : ℕ) : ℕ := m.primeFactors.sup id

def polyComplexDef_17 (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def polyDef_176 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    aux_decl_911 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (aux_sym_9553 (aux_decl_911 f a b).natAbs : ℝ)

def polyEvalDef_38 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (aux_sym_9553 (f.eval n).natAbs : ℝ)

def polyLogEvalDef : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (aux_sym_4087 (f.eval n).natAbs : ℝ)

def polyEvalDef_25 : Prop :=
  ∀ f : ℤ[X], 3 ≤ polyComplexDef_17 f → {n : ℤ | f.eval n ≠ 0 ∧ primeDef_135 (f.eval n)}.Finite

def auxDef_13191 : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ primeDef_135 (q.1 + k * q.2)}.Finite

def auxDef_9072 : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def numberFieldPolyExpDef (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def finsetSumDef_26 (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def auxDef_1023 : Prop := {t : ℕ × ℕ × ℕ × ℕ | finsetSumDef_26 t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def auxDef_11851 : Prop := auxDef_917 → polyDef_176

def auxDef_11660 : Prop := auxDef_917 → polyEvalDef_38

def auxDef_13780 : Prop := polyEvalDef_38 → polyLogEvalDef

def auxDef_7013 : Prop := auxDef_917 → polyEvalDef_25

def auxDef_7765 : Prop := auxDef_917 → auxDef_13191

def auxDef_3542 : Prop := auxDef_917 → auxDef_9072

def numberFieldDef_48 : Prop := ∀ (F : Type) [Field F] [NumberField F], numberFieldPolyDef_4 F → numberFieldPolyExpDef F

def auxDef_14176 : Prop := aux_decl_844 → polyEvalDef_25 → auxDef_1023

end AuxNs3019
