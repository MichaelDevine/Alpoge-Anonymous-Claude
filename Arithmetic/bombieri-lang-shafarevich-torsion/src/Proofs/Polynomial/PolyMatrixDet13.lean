import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Polynomial.PolyMatrixSubmodule2
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def AuxNs369 (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def aux_decl_22 (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def aux_sym_92 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def matrixDef_310 (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def polyComplexEvalDef_2 : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (aux_sym_8934 τ)

def polyComplexDef_5 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ complexDef_349 N x y

def aux_sym_5891 : Prop := polyComplexEvalDef_2 ∧ polyComplexDef_5

def matrixDetDef_13 : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, AuxNs369 g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * aux_sym_92 g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def matrixDetComplexDef_52 : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ AuxNs14 → matrixDetComplexDef_46 g z w →
    complexDef_349 (g.det / (aux_decl_22 g : ℤ) ^ 2).toNat (aux_sym_5590 z) (aux_sym_5590 w)

def matrixDetComplexDef_32 : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ AuxNs14 → w ∈ AuxNs14 → complexDef_349 N (aux_sym_5590 z) (aux_sym_5590 w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, AuxNs369 g ∧ g.det = (N : ℤ) ∧ matrixDetComplexDef_46 g z w

def auxDef_1337 : Prop := matrixDetComplexDef_52 ∧ matrixDetComplexDef_32

def complexDef_284 : Prop := ∀ (N : ℕ) (x y : ℂ), complexDef_349 N x y → complexDef_349 N y x

def complexDef_278 : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), complexDef_349 N x y → complexDef_349 M y w → ∃ K : ℕ, complexDef_349 K x w

def complexDef_544 : Prop := ∀ (N : ℕ) (x y : ℂ), complexDef_349 N x y → (complexDef_637 x ↔ complexDef_637 y)

def auxDef_9925 : Prop := complexDef_284 ∧ complexDef_278 ∧ complexDef_544

def detComplexDef_4 : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ AuxNs14 → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      matrixDetComplexDef_46 (matrixDef_310 a b c κ) τ τ ∧ AuxNs369 (matrixDef_310 a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((matrixDef_310 a b c κ).det : ℝ) ∧
          (matrixDef_310 a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def complexDef_616 : Prop := ∀ x : ℂ, complexDef_637 x ↔ ∃ N : ℕ, 2 ≤ N ∧ complexDef_349 N x x

def complexDef_285 : Prop :=
  ∀ x : ℂ, complexDef_637 x ↔ ∃ L : PeriodPair, aux_sym_1422.P.aux_sym_3518 L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def auxDef_6435 : Prop := detComplexDef_4 ∧ complexDef_616 ∧ complexDef_285

def aux_sym_3765 : Prop := matrixDetDef_13 ∧ auxDef_1337 ∧ auxDef_9925 ∧ auxDef_6435

def auxDef_14216 : Prop := aux_sym_1422.P.aux_sym_6704 ∧ aux_sym_1422.P.aux_sym_2033 ∧ aux_sym_1422.P.aux_sym_8014 ∧ aux_sym_5891 ∧ aux_sym_3765

theorem aux_lem_9471 : AuxNs369 (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem matrix_eq_lem_139 : aux_decl_22 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [aux_decl_22]

theorem det_eq_lem_27 (N : ℤ) : (aux_sym_92 N).det = N := by
  simp [aux_sym_92, Matrix.det_fin_two_of]

theorem det_eq_lem_49 (a b c κ : ℤ) : (matrixDef_310 a b c κ).det = κ * (κ + b) + a * c := by
  simp [matrixDef_310, Matrix.det_fin_two_of]
  ring

theorem det_eq_lem_13 : (matrixDef_310 1 0 1 1).det = 2 := by
  rw [det_eq_lem_49]; norm_num

theorem complex_lem_221 : matrixDetComplexDef_46 (matrixDef_310 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [det_eq_lem_13]; norm_num, ?_⟩
  simp [matrixDef_310]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end aux_sym_1422.J
