import Proofs.NumberField.NumberFieldMvpolyFinrank62

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def aux_sym_4393 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def numberFieldIdealLogDef_5 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def aux_sym_18 {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def auxDef_3873 (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def auxDef_12330 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def auxDef_4394 (d r : ℕ) : ℕ := 100 * (auxDef_12330 d + (d + 1) * r ^ 4)

def numberFieldDef_149 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ aux_sym_7133 F

def auxDef_4380 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y ∧ aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 ∧ aux_sym_2211 (-x) = aux_sym_2211 x ∧ 0 ≤ aux_sym_2211 x ∧
  (y ≠ 0 → aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y) ∧
  (x ≠ 0 → 0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ finrank ℚ F * aux_sym_2211 x) ∧ (x ≠ 0 → y ≠ 0 → aux_sym_4393 (x * y) = aux_sym_4393 x + aux_sym_4393 y) ∧
  ∀ n : ℤ, aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n ∧ aux_sym_4393 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def numberFieldPlaceIdealDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (aux_sym_7133 F) * t w

def numberFieldPlaceFinrankDef_88 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * aux_sym_4157.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    aux_sym_4393 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def numberFieldPlaceFinrankDef_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    aux_sym_2211 c ≤ aux_sym_4157.ht X + aux_sym_7133 F ∧ aux_sym_2211 a ≤ aux_sym_4157.ht X + aux_sym_7133 F + B ∧ aux_sym_2211 (c - a) ≤ aux_sym_4157.ht X + aux_sym_7133 F + B + 1 ∧
    finrank ℚ F * (aux_sym_4157.ht X - B) ≤ aux_sym_4393 c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * aux_sym_7133 F

def auxDef_917 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  numberFieldIdealLogDef_5 (Ideal.span {a}) + numberFieldIdealLogDef_5 (Ideal.span {c - a}) + numberFieldIdealLogDef_5 (Ideal.span {c}) ≤
    finrank ℚ F * aux_sym_4157.finrankIdealLogDef_6 ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def logSumProdDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - numberFieldIdealLogDef_5 I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def AuxStruct11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → aux_sym_2211 (∏ j, u j ^ k j) ≤ aux_sym_2211 y + (r : ℝ) ^ 4 * aux_sym_7133 F) ∧
    (1 - 2 / (r : ℝ)) * aux_sym_4393 y - numberFieldIdealLogDef_5 (Ideal.span {y}) ≤ aux_sym_4393 (∏ j, u j ^ (ex r j - 1))

def numberFieldFinrankLogDef_46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * aux_sym_7133 F ∧
    aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y / finrank ℚ F + r * aux_sym_7133 F ∧ aux_sym_2211 α ≤ aux_sym_2211 y / r + finrank ℚ F * aux_sym_7133 F

def numberFieldFinrankIdealDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + auxDef_12330 (finrank ℚ F) * aux_sym_7133 F ∧
    aux_sym_2211 s ≤ finrank ℚ F * aux_sym_2211 c + auxDef_12330 (finrank ℚ F) * aux_sym_7133 F

def aux_decl_646 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  aux_sym_4157.ht (y + 1) ≤ aux_sym_4157.ht y + Real.log 2 ∧ aux_sym_4157.ht (2 * y) ≤ aux_sym_4157.ht y + Real.log 2 ∧
  aux_sym_4157.ht y⁻¹ = aux_sym_4157.ht y ∧ aux_sym_4157.ht (y ^ 2) = 2 * aux_sym_4157.ht y ∧ aux_sym_4157.ht (-y) = aux_sym_4157.ht y

def numberFieldDef_148 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * aux_sym_4157.ht X - 5 ≤ aux_sym_4157.ht (aux_sym_18 X) ∧ aux_sym_4157.ht (aux_sym_18 X) ≤ 2 * aux_sym_4157.ht X + 5

def numberFieldDef_157 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  aux_sym_4157.finrankIdealLogDef_6 (aux_sym_18 X) ≤ aux_sym_4157.finrankIdealLogDef_6 X + aux_sym_4157.ht X + 2

def complexNormDef_17 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖auxDef_3873^[i] z‖ →
  ‖auxDef_3873^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def aux_sym_388 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  aux_sym_4157.finrankIdealLogDef_6 x ≤ (1 - δ) * aux_sym_4157.ht x → 5 ≤ aux_sym_4157.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    aux_sym_4157.ht x ≤ aux_sym_4157.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤ aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X

def AuxNs4832 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤ aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X →
  (auxDef_4394 (finrank ℚ F) r : ℝ) * aux_sym_7133 F ≤ aux_sym_4157.ht X →
  ∃ z : AuxStruct24 r → 𝓞 F, aux_sym_4804 (finrank ℚ F) r δ (aux_sym_4157.ht X) (auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F) z

def auxDef_9784 : Prop := aux_decl_646 → numberFieldDef_148
def auxDef_13717 : Prop := numberFieldDef_148 → numberFieldDef_157 → complexNormDef_17 → aux_sym_388
def auxDef_7303 : Prop := numberFieldPlaceIdealDef_2 → numberFieldPlaceFinrankDef_88 → auxDef_4380 → numberFieldPlaceFinrankDef_24
def auxDef_12652 : Prop := logSumProdDef → numberFieldPlaceIdealDef_2 → auxDef_4380 → AuxStruct11
def auxDef_7503 : Prop := numberFieldPlaceIdealDef_2 → auxDef_4380 → numberFieldFinrankLogDef_46

end aux_sym_5167.F
