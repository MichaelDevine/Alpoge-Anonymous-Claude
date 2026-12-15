import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLog

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def IsSubmoduleExistsPred112 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def LinIndepSubmoduleNormStruct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖

def IsSubmoduleNormLePred {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def LinIndepSubmoduleStruct2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      IsSubmoduleNormLePred b'

def LinIndepSubmoduleNormStruct2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    IsSubmoduleNormLePred b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      IsSubmoduleExistsPred112 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def LinIndepLogExpStruct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    IsSubmoduleNormLePred b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def LinIndepSubmoduleMatrixStruct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def IsMatrixEqZeroPred {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def IsMatrixAbsExistsPred12 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), IsMatrixEqZeroPred N → ∃ U : Matrix (Fin d) (Fin d) ℤ, IsMatrixEqZeroPred U ∧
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
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ finrankExpDef_4 F * N w

def InfPlaceIdealNormIdealStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExpDef_4 F * N w ≤ w u ∧ w u ≤ 3 * finrankExpDef_4 F * N w

def InfPlaceStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExpDef_4 F * w (u : F)

def MatrixLinearStruct174 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, FinrankExpStruct2 F ω

def absProdMatrixDef {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev CardStruct74 (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

structure IsMatrixComputableCardExistsPred2 (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  inf_place_exp_le_lem_6 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : CardStruct74 n r → Finset (Fin r) → ℤ
  combinatorics_graph_le_lem_2180 : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  matrix_linear_eq_zero_lem_86 : ∀ A, ∑ J, (rel A J : 𝓞 F) * absProdMatrixDef s ∅ J = 0
  matrix_det_ne_zero_lem_10 : (Matrix.of fun I A : CardStruct74 n r => ∑ J, (rel A J : 𝓞 F) * absProdMatrixDef s I.1 J).det ≠ 0
  val_fld_6678 : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧
    house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * absProdMatrixDef s ∅ J ∧ (z l = 0 → c l = 0) ∧
      ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))

def finrankLogDef_4 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + discrFinrankLogDef_4 F + Real.log (K + 1))

def IsCardExistsPred130 : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card

def IsLinIndepCardLePred : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) →
  LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    absProdMatrixDef (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J

def IsCardSumExistsPred6 {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ,
    ∀ I, ∑ J, (c J : F) * ((absProdMatrixDef s I.1 J : 𝓞 F) : F) = y I

def FinrankAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, IsCardSumExistsPred6 n s ∧
      ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)

def MatrixLinearStruct298 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), IsCardSumExistsPred6 n s → IsCardSumExistsPred6 n fun i => s i + (c : 𝓞 F)

def MatrixLinearStruct232 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (IsMatrixComputableCardExistsPred2 F n K (finrankLogDef_4 F n K))

end Arithmetic2.AllDegreesForm
