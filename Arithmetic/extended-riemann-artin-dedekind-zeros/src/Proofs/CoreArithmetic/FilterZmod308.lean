module
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Filter

open ArtinDedekindLSeries.ConvexMeasureNs188

open Classical in
def zmodDef_308 (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)

open Classical in
def zmodDef_330 (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem 0) then 0 else if x = Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem 1) then 1 else 2

end ArtinDedekindLSeries.Filter
