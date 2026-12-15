import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLogPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def IsSubmoduleExistsPred112 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def LinIndepSubmoduleNormStruct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d →
      LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i,
        ‖InnerProductSpace.gramSchmidt ℝ b i‖

def IsSubmoduleNormLePred {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def LinIndepSubmoduleStruct2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range b) ∧
      IsSubmoduleNormLePred b'

def LinIndepSubmoduleNormStruct2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ),
      LinearIndependent ℝ b →
    IsSubmoduleNormLePred b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      IsSubmoduleExistsPred112 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def LinIndepLogExpStruct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    IsSubmoduleNormLePred b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def LinIndepSubmoduleMatrixStruct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def IsMatrixEqZeroPred {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def IsMatrixAbsExistsPred12 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), IsMatrixEqZeroPred N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
      IsMatrixEqZeroPred U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def finrankExpDef_4 : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)

def finrankLogExpDef : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure FinrankExpStruct2 (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  inf_place_exp_le_lem_6 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F)
  abs_le_fld_16 : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ finrankLogExpDef F * house (a : F)
end Field

def InfPlaceIdealNormIdealStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F,
        ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExpDef_4 F * N w

def InfPlaceIdealNormIdealStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExpDef_4 F * N w ≤ w u ∧ w u ≤ 3 * finrankExpDef_4 F * N w

def InfPlaceStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExpDef_4 F * w (u : F)

def MatrixLinearStruct174 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, FinrankExpStruct2 F ω

def absProdMatrixDef {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev CardStruct74 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

end Arithmetic2.AllDegreesForm
