module
public import Proofs.WittSubspace.Subspace2DiscrLogAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def FinrankExpNormStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * formHeight ![β])) ≤ ‖σ β‖

def LogSumStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    formHeight ![∑ i, α i * (x i : F)] ≤ formHeight α + Real.log (n * absDef_380 x)

def LogSumStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ absDef_380 x' ≤ absDef_380 x ∧
        formHeight α' ≤ formHeight α + Real.log (2 * absDef_380 y)

def matrixLinearDef_740 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def matrixLinearDef_1462 {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def LinIndepNormSumStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i)) ∧ discrLogAbsDef_8 (matrixLinearDef_740 α) = discrLogAbsDef_12 α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * absDef_380 x ^ (n - 1)

def AbsStruct104 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ formHeight α ∧ 1 + formHeight α ≤ discrLogAbsDef_12 α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ absDef_380 x

def absDef_328 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (absDef_328 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end Arithmetic2.Roth.Subspace2
