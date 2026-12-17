import Proofs.Matrix.MatrixRingHomComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly11

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.N
open Matrix Complex

def matrixDef_295 {g : ℕ} (τ : aux_sym_3628 g) : Prop := τ ∈ aux_sym_5808 g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def aux_sym_27 (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def aux_sym_7693 : Prop := ∀ g, (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, matrixDef_295 (aux_sym_47 γ.1 τ)) ∧ ∀ τ : aux_sym_3628 g, matrixDef_295 τ → AuxNs143 (1 / aux_sym_27 g) τ

def auxDef_1896 (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def auxDef_7779 (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def auxDef_13846 (g : ℕ) : ℕ := 2 * auxDef_7779 g (aux_sym_27 g) * (2 * auxDef_1896 g (aux_sym_27 g))
def aux_sym_4895 (g : ℕ) : ℕ := 2 * (4 * g + 3) * aux_sym_27 g ^ 2 + 1
def auxDef_3279 (g : ℕ) : ℕ := ((2 * aux_sym_4895 g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * aux_sym_4895 g) ^ 2) ^ g) + 16
def aux_decl_875 (g : ℕ) : ℕ := 2 * aux_sym_4895 g * (auxDef_3279 g).factorial
def aux_sym_649 (g n : ℕ) : ℕ := auxDef_13846 g * aux_decl_875 g * auxDef_1896 g n
def aux_decl_456 (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def normExpSumDef (g M n : ℕ) : Prop := ∀ τ : aux_sym_3628 g, AuxNs143 (1 / n) τ → (∃ i, 1 / (aux_decl_456 g n : ℝ) ≤ ‖aux_sym_9136 M τ i‖) ∧
  (∀ i, ‖aux_sym_9136 M τ i‖ ≤ aux_decl_456 g n) ∧
  ∀ T ∈ aux_sym_1465 g M, ‖∏ i ∈ T, aux_sym_9136 M τ i‖ ≤ aux_decl_456 g n * Real.exp (-(1 / (aux_decl_456 g n : ℝ) * ∑ i, (τ i i).im))

def aux_sym_7775 : Prop := ∀ g n M, 0 < n → 0 < M → aux_sym_649 g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (aux_sym_1465 g M) ∧ normExpSumDef g M n

def ringHomComplexDef_64 : Prop := ∀ g L, 0 < L → auxDef_13846 g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ aux_sym_5808 g, ∃ τ' ∈ aux_sym_5808 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : aux_sym_6975 g → ℤ, σ (aux_sym_5344 τ fun i => (y i : ℚ) / L) =
      κ * aux_sym_5344 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def numberFieldFinrankComplexDef_8 (aux_sym_5807 : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < aux_sym_5807 g ∧ ∀ M, 0 < M → aux_sym_5807 g ∣ M →
  ∀ (τ : aux_sym_3628 g) (k : aux_sym_7320.AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M) (y : aux_sym_6119 g M → k),
    aux_sym_7320.AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = aux_sym_177 M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def mvpolyMatrixDetDef_7 (aux_sym_5807 : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < aux_sym_5807 g ∧ ∀ M, 0 < M → aux_sym_5807 g ∣ M →
  (∀ f : Option (Option (aux_sym_5475.aux_sym_6959 g)) → aux_sym_6119 g M, ∃ R : MvPolynomial (Option (Option (aux_sym_5475.aux_sym_6959 g))) ℤ, R ≠ 0 ∧
    aux_sym_3096.aux_sym_4958 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ aux_sym_5808 g, MvPolynomial.aeval (fun o => s * aux_sym_9136 M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → aux_sym_6119 g M) (f : Option (aux_sym_5475.aux_sym_6959 g) → aux_sym_6119 g M), ∃ R : MvPolynomial (Option (Option (aux_sym_5475.aux_sym_6959 g))) ℤ, R ≠ 0 ∧
    aux_sym_3096.aux_sym_4958 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ aux_sym_5808 g, MvPolynomial.aeval (fun o : Option (Option (aux_sym_5475.aux_sym_6959 g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => aux_sym_5475.aux_sym_10000 τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * aux_sym_9136 M τ (f i)) R = 0

theorem aux_lt_lem_743 (g : ℕ) : 0 < aux_sym_27 g := by unfold aux_sym_27; positivity

theorem aux_lt_lem_1270 (g : ℕ) : 0 < auxDef_13846 g := by unfold auxDef_13846 auxDef_7779 auxDef_1896; positivity

theorem aux_lt_lem_1157 (g n : ℕ) : 0 < aux_sym_649 g n := by
  have := aux_lt_lem_1270 g
  unfold aux_sym_649 aux_decl_875 aux_sym_4895 auxDef_1896; positivity

end aux_sym_9078.N
