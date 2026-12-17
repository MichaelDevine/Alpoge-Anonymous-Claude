module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.Weierstrass.WeierstrassRingHomComplex
public import Proofs.Weierstrass.WeierstrassRingHom

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def matrixDetComplexDef_48 (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℂ :=
  (X.det : ℂ) / ((X 1 0 : ℂ) * τ + X 1 1)

end AuxNs3019.AuxNs273
