module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310
public import Proofs.PolynomialRings.AbelianHeightsMatrixNormExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def IsSubmoduleExistsPred54 (g M : ℕ) : Prop :=
  ∃ s : Finset (combinatoricsGraphDef_64 g), (IsAbsMemPred30 g M : Set (combinatoricsGraphDef_64 g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M))) (s : Set (combinatoricsGraphDef_64 g))

def IsCardLePred74 (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (IsAbsMemPred30 g M) ≤ Fintype.card (matrixDef_596 g)

def IsSumExistsPred138 (g M : ℕ) : Prop :=
  ∀ F ∈ IsAbsMemPred30 g M, ∃ (D : ℕ) (G : ℕ → combinatoricsGraphDef_64 g),
    (∀ d, G d ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def MvpolyPolyNormStruct2 (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → combinatoricsGraphDef_64 g) (P : combinatoricsGraphDef_64 g),
    (∀ i, F i ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 k (F i)) → 0 < k → P ∈ IsAbsMemPred30 g M →
    WittSubspaceNs1122 (k * T) P → (∃ C : ℝ, ∀ x : absDef_104 g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def LinIndepStruct8 (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → combinatoricsGraphDef_64 g), (∀ i, F i ∈ IsAbsMemPred30 g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}) F → LinearIndependent ℂ F

def IsMatrixLinearExistsPred362 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    IsSubmoduleExistsPred54 g M ∧ IsCardLePred74 g M ∧ IsSumExistsPred138 g M ∧ MvpolyPolyNormStruct2 g M ∧
      LinIndepStruct8 g M

def IsMatrixLinearEqPred200 (g M : ℕ) : Prop :=
  IsSubmoduleExistsPred54 g M ∧ IsCardLePred74 g M ∧ IsSumExistsPred138 g M ∧ MvpolyPolyNormStruct2 g M ∧
    LinIndepStruct8 g M

end Arithmetic2.AbelianHeights
