module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart3

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def detMatrixDef_4 (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℂ :=
  (X.det : ℂ) / ((X 1 0 : ℂ) * τ + X 1 1)

end Corollaries.ConvexMeasureNs62
