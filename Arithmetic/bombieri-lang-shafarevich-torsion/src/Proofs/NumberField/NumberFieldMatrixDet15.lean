import Proofs.NumberField.NumberFieldMvpolyMatrix7

namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def matrixSubringComapDef (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure AuxNs186 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  fld_1968 : IsUnit E.det

noncomputable def matrixTraceDef (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def AuxNs5113 (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, AuxNs186 j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ matrixSubringComapDef j, Uᵀ * F a * U = F b

def AuxNs4926 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ matrixSubringComapDef j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ matrixSubringComapDef j ∧ matrixTraceDef E S ≤ t}

def matrixDef_146 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def matrix_card_aux : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → AuxNs186 j E → AuxNs5113 (blockDiagonal fun _ : Fin 4 => j) N → AuxNs4926 j E (H N)

def AuxNs169 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → AuxNs186 j E → AuxNs4926 j E t → ∀ e ∈ matrixSubringComapDef j, e * e = e →
    matrixDef_146 j e (H t).factorial

abbrev matrixComplexDef_84 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def AuxNs5872 (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def AuxNs5040 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, AuxNs2092.K.aux_sym_4990 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω, k • N *ᵥ z ∈ Λ

open SchemeGaloisNs NumberField in
def numberFieldFinrankDef_82 (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ aux_sym_3628 A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) →
    RingHomComplexDerivStruct (U := U) t u → P u.ker

def AuxNs6634 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := AuxNs2092.K.aux_sym_4990 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ auxDef_170 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ auxDef_170 Ω

def matrixComplexComputableDef_4 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankDef_82 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, AuxNs6634 Λ Ω ∧
    ∀ j, AuxNs5872 (matrixComplexDef_84 Ω) j → AuxNs5113 (blockDiagonal fun _ : Fin 4 => j) (H n)

def computableDef_162 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankDef_82 n (AuxNs5040 · (H n).factorial)

def complexComputableFinsetDef : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ numberFieldFinrankDef_82 n fun {g} Λ => ∃ Λ' ∈ S g, linearMapComplexDef_27 Λ Λ'

end AuxNs4304
