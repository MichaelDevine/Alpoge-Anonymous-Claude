module
public import Proofs.Matrix.MatrixDetLinearMap12
public import Proofs.MvPolynomial.MvpolyMatrixComplex42

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def submoduleFinsetDef_6 (g M : ℕ) : Prop :=
  ∃ s : Finset (aux_sym_765 g), (aux_sym_7552 g M : Set (aux_sym_765 g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) (s : Set (aux_sym_765 g))

def cardDef_86 (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (aux_sym_7552 g M) ≤ Fintype.card (optionDef_95 g)

def finsetSumDef_150 (g M : ℕ) : Prop :=
  ∀ F ∈ aux_sym_7552 g M, ∃ (D : ℕ) (G : ℕ → aux_sym_765 g),
    (∀ d, G d ∈ aux_sym_7552 g M ∧ AuxNs6355 d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def mvpolyNormFinsetDef (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → aux_sym_765 g) (P : aux_sym_765 g),
    (∀ i, F i ∈ aux_sym_7552 g M ∧ AuxNs6355 k (F i)) → 0 < k → P ∈ aux_sym_7552 g M →
    AuxNs6355 (k * T) P → (∃ C : ℝ, ∀ x : aux_sym_1936 g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def intermediateFieldLinIndepComplexDef (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → aux_sym_765 g), (∀ i, F i ∈ aux_sym_7552 g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {auxDef_11426 M}) F → LinearIndependent ℂ F

def auxDef_8410 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    submoduleFinsetDef_6 g M ∧ cardDef_86 g M ∧ finsetSumDef_150 g M ∧ mvpolyNormFinsetDef g M ∧
      intermediateFieldLinIndepComplexDef g M

def auxDef_1692 (g M : ℕ) : Prop :=
  submoduleFinsetDef_6 g M ∧ cardDef_86 g M ∧ finsetSumDef_150 g M ∧ mvpolyNormFinsetDef g M ∧
    intermediateFieldLinIndepComplexDef g M

end aux_sym_5167.aux_sym_6953
