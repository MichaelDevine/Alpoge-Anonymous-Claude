module
public import Proofs.NumberField.NumberFieldPlacePoly8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.aux_sym_141
open Polynomial aux_sym_5167.AuxNs4620.Frame

variable {F : Type} [Field F]

def polyDef_53 (f : F[X]) (t : F) : F := resultant (polyEvalDef f t) (derivative (polyEvalDef f t))

def polyISupDef (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (polyCoeffDef_12 g i)

def auxDef_4086 (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def polyLogDef (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (polyEvalDef_19 N f t y i)) - auxDef_4086 N f.natDegree * Real.log (w (polyDef_53 f t)) -
    AuxNs336 N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (polyISupDef w (polyEvalDef f t))

def auxDef_2097 (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end aux_sym_5167.AuxNs4620.Frame.aux_sym_141
