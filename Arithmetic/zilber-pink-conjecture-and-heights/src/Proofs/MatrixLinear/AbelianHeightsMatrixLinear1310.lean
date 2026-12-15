module
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix596

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic2.PolynomialRingsNs260

def matrixLinearDef_1310 (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def IsAbsMemPred30 (g M : ℕ) : Subalgebra ℚ (combinatoricsGraphDef_64 g) :=
  sInf {S | algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M) ∈ S ∧ (∀ c, matrixSumMatrixDef_10 M c ∈ S) ∧ (∀ E, matrixDetDef_70 M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : matrixDef_596 g),
      cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F) ∈ S}

def IsMatrixLinearEqPred618 {M : ℕ} (a b : CoreArithmeticNs3768 g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure MatrixLinearNs1210 (g M : ℕ) where
  map : (matrixDef_596 g → ℂ) → matrixDef_596 g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (absDef_104 g)
  mapsTo : Set.MapsTo map (absDef_104 g) (absDef_104 g)
  surjOn : Set.SurjOn map (absDef_104 g) (absDef_104 g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  prop_fld_2376 : ∀ x : absDef_104 g, matrixDef_182 (map x) = act (matrixDef_182 x.1)
  map_none : ∀ x : absDef_104 g, map x none = x.1 none * factor (matrixDef_182 x.1)
  polynomial_rings_ne_zero_lem_186 : ∀ τ, Siegel τ → factor τ ≠ 0
  perm : Equiv.Perm (CoreArithmeticNs3768 g M)
  val_fld_912 : Equiv.Perm (CoreArithmeticNs3768 g 2)
  exponent : CoreArithmeticNs3768 g M → ℕ
  val_fld_808 : ℕ
  val_fld_1910 : ℕ
  prop_fld_594 : ∀ a s, IsCombinatoricsGraphEqPred28 a s → IsCombinatoricsGraphEqPred28 (perm a) (val_fld_912 s)
  prop_fld_1462 : ∀ a b, IsMatrixLinearEqPred618 a b → IsMatrixLinearEqPred618 (perm a) (perm b)
  sum_eq_of_matrix_lem_112 : ∀ τ, Siegel τ → ∀ a,
    matrixDef_668 M τ a = matrixLinearDef_1310 M ^ exponent a * factor τ * matrixDef_668 M (act τ) (perm a)
  matrix_det_eq_lem_366 : ∀ τ, Siegel τ → ∀ E : Fin g → CoreArithmeticNs3768 g M,
    matrixDetMatrixDef_14 M τ E = matrixLinearDef_1310 M ^ (val_fld_1910 + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      matrixDetMatrixDef_14 M (act τ) (perm ∘ E)
  det_deriv_eq_fld : ∀ x : absDef_104 g, LinearMap.det (fderiv ℂ map x : (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) =
    matrixLinearDef_1310 M ^ val_fld_808 * factor (matrixDef_182 x.1) ^ (2 * g + 3)

def MatrixLinearNs1210.matrixLinearDef_40 {M : ℕ} (Γ : MatrixLinearNs1210 g M) : combinatoricsGraphDef_64 g →ₐ[ℂ] combinatoricsGraphDef_64 g :=
  MatrixLinearNs2920.matrixLinearDef_40 Γ.map Γ.contDiffOn Γ.mapsTo

def CoreArithmeticNs2814 (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ Γ : MatrixLinearNs1210 g M, CombinatoricsGraphNs200 c (Γ.act τ)

def IsMatrixLinearExistsPred10 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → CoreArithmeticNs2814 g M c

end Arithmetic2.AbelianHeights
