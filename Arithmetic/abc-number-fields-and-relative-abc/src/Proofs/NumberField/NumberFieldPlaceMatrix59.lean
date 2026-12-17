import Proofs.NumberField.NumberFieldMvpolyFinrank134

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def submoduleInnerProdNormDef_2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def submoduleDef_107 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d →
      LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i,
        ‖InnerProductSpace.gramSchmidt ℝ b i‖

def submoduleInnerProdNormDef {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def submoduleLinIndepInnerProdDef_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range b) ∧
      submoduleInnerProdNormDef b'

def submoduleLinIndepInnerProdDef_3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ),
      LinearIndependent ℝ b →
    submoduleInnerProdNormDef b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      submoduleInnerProdNormDef_2 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def linIndepInnerProdNormDef : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    submoduleInnerProdNormDef b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def submoduleLinIndepInnerProdDef : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def matrixDef_124 {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def matrixLogDef : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), matrixDef_124 N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
      matrixDef_124 U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def finrankExpDef : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)

def finrankExpLogDef : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure FinrankExpStruct (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  aux_sym_7599 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F)
  fld_2188 : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ finrankExpLogDef F * house (a : F)
end Field

def numberFieldPlaceProdDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F,
        ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExpDef F * N w

def numberFieldPlaceProdDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExpDef F * N w ≤ w u ∧ w u ≤ 3 * finrankExpDef F * N w

def numberFieldPlaceDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExpDef F * w (u : F)

def numberFieldDef_100 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, FinrankExpStruct F ω

def auxDef_10582 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev finsetCardDef_41 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

end aux_sym_5167.aux_sym_10058
