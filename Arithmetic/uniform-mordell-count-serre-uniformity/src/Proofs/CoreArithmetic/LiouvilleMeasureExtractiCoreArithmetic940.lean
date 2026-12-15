module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} [Fintype V]

def coreArithmeticDef_940 (θ : ℝ) (p : EuclideanPlaneR2) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def coreArithmeticDef_100 (K : Set EuclideanPlaneR2) (θ : ℝ) : ℝ := sSup (coreArithmeticDef_940 θ '' K)

def integralDef_36 (K : Set EuclideanPlaneR2) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, coreArithmeticDef_100 K θ) / 2

def integralDef_24 (y : V → EuclideanPlaneR2) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, coreArithmeticDef_100 (Set.range y) θ) / 2

def integralDef_10 (y : V → EuclideanPlaneR2) : ℝ := (∫ θ in Real.pi..2 * Real.pi, coreArithmeticDef_100 (Set.range y) θ) / 2

end PlacedTensorLiouville.LiouvilleMeasureExtraction
