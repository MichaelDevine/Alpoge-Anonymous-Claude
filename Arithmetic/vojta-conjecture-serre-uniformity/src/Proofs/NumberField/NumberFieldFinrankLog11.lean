module
public import Proofs.NumberField.NumberFieldPolyFinrank2
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField Height IsDedekindDomain Real Module aux_sym_5167.AuxNs1866

def numberFieldFinrankLogDef_38 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), auxDef_1262 ρ → prodDef_77 ρ x ≠ 0 →
    logHeight₁ x ≤ auxDef_13439 ρ x + finrank ℚ L * log 2 ∧
      sumDef_41 ρ ≤ 3 * (k + 1) * (auxDef_13439 ρ x + finrank ℚ L * log 2)

def numberFieldDef_8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), auxDef_1262 ρ → prodDef_77 ρ x ≠ 0 → prodDef_77 ρ x₀ ≠ 0 →
    z ^ N * prodDef_77 ρ x₀ = prodDef_77 ρ x → v ∉ auxDef_7956 ρ → v ∉ auxDef_8720 ρ x₀ → v ∈ auxDef_8720 ρ x →
    ∀ m : ℤ, (∀ a, m ≤ aux_sym_7900 v (x - aux_decl_388 ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        aux_sym_7900 v (finsetProdDef_15 ρ x) - ((k + 3).choose 2 : ℤ) * m

def numberFieldFinrankLogDef_89 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), auxDef_1262 ρ → prodDef_77 ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ aux_sym_7900 v (x - aux_decl_388 ρ a)⁻¹) →
      (w v : ℤ) ≤ aux_sym_7900 v (finsetProdDef_15 ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * aux_sym_4393 v ≤
      ((k + 3).choose 2 : ℝ) * auxDef_13439 ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def numberFieldFinrankLogDef_120 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), auxDef_1262 ρ →
    prodDef_77 ρ x ≠ 0 → prodDef_77 ρ x₀ ≠ 0 → z ^ N * prodDef_77 ρ x₀ = prodDef_77 ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * sumDef_93 (auxDef_8720 ρ x \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * auxDef_13439 ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def auxDef_5077 : Prop := numberFieldDef_8 → numberFieldFinrankLogDef_89 → numberFieldFinrankLogDef_120

def numberFieldDef_125 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), sumDef_93 {v : HeightOneSpectrum (𝓞 L) | aux_sym_7900 v y ≠ 0} ≤
    2 * logHeight₁ y

def auxDef_6622 : Prop := numberFieldSumDef_13 → numberFieldSumDef_10 → numberFieldDef_177 → numberFieldDef_125

def numberFieldFinrankDef_2 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), auxDef_1262 ρ →
    prodDef_77 ρ x ≠ 0 → prodDef_77 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      sumDef_93 (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀) ≤ c * (auxDef_13439 ρ x + finrank ℚ L)

def auxDef_7041 : Prop := numberFieldFinrankLogDef_38 → numberFieldDef_125 → numberFieldDef_177 → numberFieldFinrankDef_2

end aux_sym_5167.AuxNs4620
