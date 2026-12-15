module
public import Proofs.MatrixLinear.Subspace2FinrankExpNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def matrixLinearDef_718 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def matrixLinearDef_984 {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def LinIndepNormAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => matrixLinearDef_718 α (id i)) ∧ discrLogAbsDef_8 (matrixLinearDef_718 α) ≤ discrLogAbsDef_12 α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α (id i) j) *
          (matrixLinearDef_984 σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, absDef_110 (q * σ (α i))

def FinrankExpAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    absDef_380 (matrixLinearDef_984 σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) * |(q : ℝ)|

def FinrankLinIndepLogStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (formHeight α + Real.log (2 * absDef_380 (matrixLinearDef_984 σ α q))))) ≤
        absDef_110 (q * σ (α i))

def FinrankLinIndepLogStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ matrixLinearDef_984 σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (absDef_380 y) +
        (Module.finrank ℚ F : ℝ) * (formHeight α + Real.log (((n : ℝ) + 1) * absDef_380 y))

def matrixLinearDef_884 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end Arithmetic2.Roth.Subspace2
