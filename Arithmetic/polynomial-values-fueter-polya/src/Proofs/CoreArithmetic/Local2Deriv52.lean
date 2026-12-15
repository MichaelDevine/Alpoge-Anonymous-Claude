module
public import Proofs.WittSubspace.FrameDefsAbs322

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Local2
open Polynomial Arithmetic2.AbelianHeightsRootsNs.Frame

variable {F : Type} [Field F]

def derivDef_52 (f : F[X]) (t : F) : F := resultant (wittSubspaceDef_32 f t) (derivative (wittSubspaceDef_32 f t))

def coreArithmeticDef_2160 (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (coeffNatDegDef g i)

def coreArithmeticDef_872 (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def logNatDegDef (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (IsMatrixDerivNatDegLtPred N f t y i)) - coreArithmeticDef_872 N f.natDegree * Real.log (w (derivDef_52 f t)) -
    MatrixLinearNs108 N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (coreArithmeticDef_2160 w (wittSubspaceDef_32 f t))

def IsMvpolyPolyPropPred52 (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end Arithmetic2.AbelianHeightsRootsNs.Frame.Local2
