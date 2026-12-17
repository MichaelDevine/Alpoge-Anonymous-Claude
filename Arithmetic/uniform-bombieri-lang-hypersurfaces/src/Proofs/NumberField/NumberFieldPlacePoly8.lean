module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame
open Polynomial NumberField Height

section Defs
variable {F : Type} [Field F]

def polyEvalDef_17 (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.1 ^ N = f.eval p.2}

def polyEvalDef_36 (N : ℕ) (f : F[X]) : Set F := {t | f.eval t ≠ 0 ∧ ∃ y : F, y ^ N = f.eval t}

def polyDef_146 (g : F[X]) : F[X] := taylor (-(g.nextCoeff / (g.natDegree : F))) g

def polyCoeffDef_12 (g : F[X]) : Fin (g.natDegree - 1) → F :=
  fun i => (polyDef_146 g).coeff (g.natDegree - (i + 2)) ^ (g.natDegree.factorial / (i + 2))

def numberFieldPolyDef_25 [NumberField F] (g : F[X]) : ℝ := logHeight (polyCoeffDef_12 g) / (g.natDegree.factorial : ℝ)

def polyEvalDef (f : F[X]) (t : F) : F[X] := C (f.eval t)⁻¹ * (taylor t f).reverse

def aux_decl_633 [NumberField F] (f : F[X]) (t : F) : ℝ := numberFieldPolyDef_25 (polyEvalDef f t)

def polyEvalDef_35 (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i] f).eval t
  else if i = f.natDegree then t
  else if i = f.natDegree + 1 then t + 1
  else if i = f.natDegree + 2 then 1 + 1 / t
  else 1 + y

def polyEvalDef_19 (N : ℕ) (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i + 1] f).eval t / (derivative^[i] f).eval t
  else if i = f.natDegree then 1 / t
  else if i = f.natDegree + 1 then 1 / (t + 1)
  else if i = f.natDegree + 2 then -1 / (t * (t + 1))
  else (derivative f).eval t / ((N : F) * y ^ (N - 1) * (1 + y))

def polyMatrixFinsetDef (M : ℕ) (γ : Matrix (Fin 2) (Fin 2) F) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (M + 1), C (f.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (M - i)

end Defs

def AuxNs168 {F : Type} [Field F] [NumberField F] (N : ℕ) (f : F[X]) (w : FinitePlace F) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

def AuxNs336 (N M : ℕ) : ℝ := 1 - (M : ℝ) / ((N : ℝ) * ((M : ℝ) - 2))

def auxDef_190 (𝒟 : Set ℕ) : Prop := aux_sym_5167.V.numberFieldFinrankFinsetDef_17 𝒟 fun C L => C * (1 + L)

end aux_sym_5167.AuxNs4620.Frame
