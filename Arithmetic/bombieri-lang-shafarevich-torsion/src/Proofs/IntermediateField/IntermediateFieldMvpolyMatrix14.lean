import Mathlib

namespace AuxNs
open MvPolynomial
noncomputable section

abbrev aux_sym_7787 : Type := AlgebraicClosure ℚ

structure AuxNs1847 (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) aux_sym_7787
  homogeneous : ∀ i, (F i).IsHomogeneous d
  aux_sym_8135 : ∀ y : Fin (N + 1) → aux_sym_7787, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def AuxNs1847.aux_decl_327 (f : AuxNs1847 N d) (x : Fin (N + 1) → aux_sym_7787) (n : ℕ) : Fin (N + 1) → aux_sym_7787 :=
  (fun y i => eval y (f.F i))^[n] x

def AuxNs1847.aux_sym_211 (f : AuxNs1847 N d) : MvPolynomial (Fin (N + 1)) aux_sym_7787 := (Matrix.of fun i j => pderiv j (f.F i)).det

def AuxNs1847.mvpolyEvalDef_15 (f : AuxNs1847 N d) (x : Fin (N + 1) → aux_sym_7787) (W : Set (MvPolynomial (Fin (N + 1)) aux_sym_7787)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.aux_decl_327 x n) A = 0}

def mvpolyDef_245 (W : Set (MvPolynomial (Fin (N + 1)) aux_sym_7787)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def intermediateFieldMvpolyAevalDef_4 (W : Set (MvPolynomial (Fin (N + 1)) aux_sym_7787)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra aux_sym_7787 L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg aux_sym_7787 (IntermediateField.adjoin aux_sym_7787 (Set.range y)) ≤ 1

def finsetDef_150 (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def AuxNs1909 : Prop := ∀ (d : ℕ) (f : AuxNs1847 2 d), 2 ≤ d → ∀ x : Fin 3 → aux_sym_7787, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) aux_sym_7787), mvpolyDef_245 W → finsetDef_150 (f.mvpolyEvalDef_15 x W)

def AuxNs6255 : Prop := ∀ (N d : ℕ) (f : AuxNs1847 N d), 2 ≤ d → ∀ x : Fin (N + 1) → aux_sym_7787, x ≠ 0 →
  (f.mvpolyEvalDef_15 x {f.aux_sym_211}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) aux_sym_7787), mvpolyDef_245 W → intermediateFieldMvpolyAevalDef_4 W →
    finsetDef_150 (f.mvpolyEvalDef_15 x W)

end
end AuxNs
