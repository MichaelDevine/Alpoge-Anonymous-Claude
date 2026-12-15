import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open MvPolynomial

structure AbelianHeightsNs180 (K : Type) [Field K] (de : ℕ) where
  F : MvPolynomial (Fin 2) K
  G : MvPolynomial (Fin 2) K
  val_fld_2882 : F.IsHomogeneous de
  val_fld_970 : G.IsHomogeneous de
  matrix_linear_eq_zero_lem_812 : ∀ v : Fin 2 → AlgebraicClosure K, v ≠ 0 →
    MvPolynomial.aeval v F ≠ 0 ∨ MvPolynomial.aeval v G ≠ 0

variable {K : Type} [Field K] {de : ℕ}

noncomputable def AbelianHeightsNs180.arithmeticAction (f : AbelianHeightsNs180 K de) (v : Fin 2 → K) : Fin 2 → K :=
  ![MvPolynomial.eval v f.F, MvPolynomial.eval v f.G]

def mvpolyPolyMatrixDef_112 : Option K → Fin 2 → K
  | some a => ![a, 1]
  | none => ![1, 0]

noncomputable def mvpolyPolyMatrixDef_76 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  ∑ j, C (M i j) * X j

noncomputable def mvpolyPolyMvpolyDef_282 (u : GL (Fin 2) K) (F G : MvPolynomial (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  C ((u : Matrix (Fin 2) (Fin 2) K) i 0) *
      bind₁ (mvpolyPolyMatrixDef_76 ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) F +
    C ((u : Matrix (Fin 2) (Fin 2) K) i 1) *
      bind₁ (mvpolyPolyMatrixDef_76 ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) G

noncomputable def mvpolyPolyDef_92 (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) :
    Fin 2 × Fin (de + 1) → K :=
  fun p => (P p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (de - (p.2 : ℕ)))

section NumberField

variable [NumberField K]

noncomputable def logHeightMvpolyPolyDef (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) : ℝ :=
  Height.logHeight (mvpolyPolyDef_92 de P)

noncomputable def logHeightDef_4 (f : AbelianHeightsNs180 K de) (x : Option K) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => Height.logHeight (f.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x)) / (de : ℝ) ^ n)

noncomputable def size (f : AbelianHeightsNs180 K de) : ℝ :=
  (Module.finrank ℚ K : ℝ) + ⨅ u : GL (Fin 2) K, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G)

end NumberField

def ContainsSpecialLinear (de : ℕ) : Prop :=
  ∃ B C η : ℝ, 0 < B ∧ 0 < C ∧ 0 < η ∧
    ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de),
      (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, logHeightDef_4 f x ≤ η * size f) →
      size f ≤ C * (Module.finrank ℚ K : ℝ) *
        (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)|)

def MatrixLinearNs1690 (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinear de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)),
        (∀ x ∈ T, logHeightDef_4 f x ≤
            size f / ((c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ))) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end MatrixLinearNs184
