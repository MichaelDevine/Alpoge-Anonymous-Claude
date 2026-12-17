module
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs3378
open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

section
variable {F : Type} [Field F] [NumberField F]

def coeffSumDef_11 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def finrankLogDef_2 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def aux_sym_8606 {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def auxDef_3628 {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ aux_sym_8606 b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def auxDef_4735 {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, aux_sym_8606 b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def AuxNs5459 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def auxDef_9895 (m d : ℕ) (C : ℝ) : Prop := ∀ N, AuxNs5459 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * finrankLogDef_2 F + 200 * m ^ 2 * (coeffSumDef_11 f + 1) + C

def aux_sym_311 : Prop := ∀ m d, ∃ C, auxDef_9895 m d C
def computableDef_177 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, auxDef_9895 m d (C m d)

def auxDef_2438 (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, SharpInequalityAtInternal d ε C

def numberFieldFinrankSumDef_10 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → auxDef_4735 b 2 α x → auxDef_2438 (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (auxDef_3628 b + finrankLogDef_2 F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def numberFieldFinrankSumDef_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → auxDef_4735 b 3 α x → auxDef_2438 (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (auxDef_3628 b + finrankLogDef_2 F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def numberFieldFinrankSumDef_4 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → auxDef_4735 b n α x →
    auxDef_2438 (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (auxDef_3628 b + finrankLogDef_2 F + 1) + C + 3 * ∑ i, ht (α i) + 10

def auxDef_7724 : Prop := ∀ (m d : ℕ) (C : ℝ), auxDef_2438 (54 * m.factorial * d) (1 / 67) C → auxDef_9895 m d (17 * C)

def aux_decl_646 : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def intermediateFieldNumberFieldPolyDef_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def auxDef_6565 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    finrankLogDef_2 L ≤ finrankLogDef_2 F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def intermediateFieldNumberFieldAlgHomDef_4 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, aux_sym_8606 b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    auxDef_3628 (algebraMap F L ∘ b) + finrankLogDef_2 L ≤ auxDef_3628 b + finrankLogDef_2 F + Real.log n
def auxDef_12419 : Prop := intermediateFieldNumberFieldPolyDef_3 → auxDef_6565 → intermediateFieldNumberFieldAlgHomDef_4

def numberFieldFinrankAlgHomDef_7 : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, aux_sym_8606 b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      auxDef_3628 (algebraMap F L ∘ b) + finrankLogDef_2 L ≤ auxDef_3628 b + finrankLogDef_2 F + k * Real.log n
def auxDef_8611 : Prop := intermediateFieldNumberFieldAlgHomDef_4 → numberFieldFinrankAlgHomDef_7

def numberFieldAlgHomDef_11 : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), auxDef_4735 b n α x →
    auxDef_4735 (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def aux_decl_607 {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def numberFieldLogDef_24 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, aux_sym_8606 b v → aux_decl_607 (v.valuation F) k u) →
    finrankIdealLogDef_6 u ≤ auxDef_3628 b + (3 * ht u + Real.log 2) / k

def valuationDef_12 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    aux_decl_607 v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def valuationDef_16 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    aux_decl_607 v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def auxDef_4826 : Prop := aux_decl_646 → numberFieldFinrankAlgHomDef_7 → numberFieldAlgHomDef_11 → numberFieldLogDef_24 → valuationDef_12 → numberFieldFinrankSumDef_10
def auxDef_2079 : Prop := aux_decl_646 → numberFieldFinrankAlgHomDef_7 → numberFieldAlgHomDef_11 → numberFieldLogDef_24 → valuationDef_16 → numberFieldFinrankSumDef_9
def auxDef_1433 : Prop := aux_decl_646 → numberFieldLogDef_24 → numberFieldFinrankSumDef_4

def intermediateFieldNumberFieldPolyDef_6 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    finrankLogDef_2 L ≤ finrankLogDef_2 F + f.natDegree * (coeffSumDef_11 f + 2)
def auxDef_4342 : Prop := aux_decl_646 → intermediateFieldNumberFieldPolyDef_3 → auxDef_6565 → intermediateFieldNumberFieldPolyDef_6

def AuxNs429 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ coeffSumDef_11 f + 1) ∧ finrankLogDef_2 L ≤ finrankLogDef_2 F + f.natDegree ^ 2 * (coeffSumDef_11 f + 2)
def auxDef_12027 : Prop := aux_decl_646 → intermediateFieldNumberFieldPolyDef_6 → AuxNs429

def numberFieldSumDef_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ auxDef_3628 b ∧ auxDef_3628 b ≤ 2 * ∑ i, ht (b i)

def auxDef_400 : Prop := aux_decl_646 → AuxNs429 → numberFieldSumDef_9 → numberFieldFinrankSumDef_10 → numberFieldFinrankSumDef_9 → numberFieldFinrankSumDef_4 → auxDef_7724
def auxDef_8495 : Prop := auxDef_7724 → (auxDef_2601 → aux_sym_311) ∧ (computableDef_48 → computableDef_177)

end aux_sym_5167.AuxNs3378
