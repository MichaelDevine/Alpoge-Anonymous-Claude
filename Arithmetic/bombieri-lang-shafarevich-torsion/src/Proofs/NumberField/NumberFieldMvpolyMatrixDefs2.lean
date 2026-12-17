import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open MvPolynomial

structure AuxNs2124 (K : Type) [Field K] (de : ℕ) where
  F : MvPolynomial (Fin 2) K
  G : MvPolynomial (Fin 2) K
  fld_1286 : F.IsHomogeneous de
  fld_449 : G.IsHomogeneous de
  aux_sym_5360 : ∀ v : Fin 2 → AlgebraicClosure K, v ≠ 0 →
    MvPolynomial.aeval v F ≠ 0 ∨ MvPolynomial.aeval v G ≠ 0

variable {K : Type} [Field K] {de : ℕ}

noncomputable def AuxNs2124.aux_sym_47 (f : AuxNs2124 K de) (v : Fin 2 → K) : Fin 2 → K :=
  ![MvPolynomial.eval v f.F, MvPolynomial.eval v f.G]

def aux_sym_8458 : Option K → Fin 2 → K
  | some a => ![a, 1]
  | none => ![1, 0]

noncomputable def mvpolyDef_183 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  ∑ j, C (M i j) * X j

noncomputable def mvpolyMatrixDef_16 (u : GL (Fin 2) K) (F G : MvPolynomial (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  C ((u : Matrix (Fin 2) (Fin 2) K) i 0) *
      bind₁ (mvpolyDef_183 ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) F +
    C ((u : Matrix (Fin 2) (Fin 2) K) i 1) *
      bind₁ (mvpolyDef_183 ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) G

noncomputable def coeffDef_3 (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) :
    Fin 2 × Fin (de + 1) → K :=
  fun p => (P p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (de - (p.2 : ℕ)))

section NumberField

variable [NumberField K]

noncomputable def mvpolyDef_161 (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) : ℝ :=
  Height.logHeight (coeffDef_3 de P)

noncomputable def filterDef_7 (f : AuxNs2124 K de) (x : Option K) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => Height.logHeight (f.aux_sym_47^[n] (aux_sym_8458 x)) / (de : ℝ) ^ n)

noncomputable def size (f : AuxNs2124 K de) : ℝ :=
  (Module.finrank ℚ K : ℝ) + ⨅ u : GL (Fin 2) K, mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G)

end NumberField

def aux_sym_6058 (de : ℕ) : Prop :=
  ∃ B C η : ℝ, 0 < B ∧ 0 < C ∧ 0 < η ∧
    ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de),
      (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, filterDef_7 f x ≤ η * size f) →
      size f ≤ C * (Module.finrank ℚ K : ℝ) *
        (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)|)

def AuxNs4199 (de : ℕ) : Prop :=
  2 ≤ de → aux_sym_6058 de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)),
        (∀ x ∈ T, filterDef_7 f x ≤
            size f / ((c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ))) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end AuxNs604
