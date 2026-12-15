import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12

namespace CoreArithmeticNs2522

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def matrixMatrixDef_220 (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure MatrixLinearNs54 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  matrix_eq_fld : IsUnit E.det

noncomputable def matrixMatrixDef_10 (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def MatrixLinearNs2098 (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, MatrixLinearNs54 j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ matrixMatrixDef_220 j, Uᵀ * F a * U = F b

def CoreArithmeticNs2872 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ matrixMatrixDef_220 j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ matrixMatrixDef_220 j ∧ matrixMatrixDef_10 E S ≤ t}

def IsMatrixMatrixExistsPred8 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def IsMatrixComputableCardExistsPred2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → MatrixLinearNs54 j E → MatrixLinearNs2098 (blockDiagonal fun _ : Fin 4 => j) N → CoreArithmeticNs2872 j E (H N)

def PolynomialRingsNs46 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → MatrixLinearNs54 j E → CoreArithmeticNs2872 j E t → ∀ e ∈ matrixMatrixDef_220 j, e * e = e →
    IsMatrixMatrixExistsPred8 j e (H t).factorial

abbrev matrixMatrixDef_136 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def MatrixLinearNs2484 (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def CoreArithmeticNs2958 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, k • N *ᵥ z ∈ Λ

open SchemesCurvesGaloisNs4 NumberField in
def IsSchemesCurvesPropPred70 (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ ArtinGaloisNs1088 A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) →
    SchemesCurvesStruct78 (U := U) t u → P u.ker

def MatrixLinearNs2824 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ matrixMatrixDef_12 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ matrixMatrixDef_12 Ω

def IsMatrixComputableExistsPred8 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsSchemesCurvesPropPred70 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixLinearNs2824 Λ Ω ∧
    ∀ j, MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j → MatrixLinearNs2098 (blockDiagonal fun _ : Fin 4 => j) (H n)

def IsComputableExistsPred190 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsSchemesCurvesPropPred70 n (CoreArithmeticNs2958 · (H n).factorial)

def IsComputableCardExistsPred2 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ IsSchemesCurvesPropPred70 n fun {g} Λ => ∃ Λ' ∈ S g, IsPolynomialRingsIffPred28 Λ Λ'

end CoreArithmeticNs2522
