module
public import Proofs.ArtinGalois.VSubmodule132
public import Proofs.SchemesCurves.VPolynomialRingsEq
public import Proofs.ArtinGalois.VArtinGaloisIffPart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
variable (k) in
def IsDerivCoeffExistsPred2 (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
variable (k) in
open Classical in
def matrixLinearDef_196 (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def artinGaloisDef_216 (x : F) (P : CoreArithmeticNs226 k F) : ℤ := P.nat_deg_exists_lem (matrixLinearDef_196 k P.u x)

variable (k) in
open Classical in
def submoduleSuppDef (x : F) : CoreArithmeticNs1746 k F :=
  if h : (Function.support fun P : CoreArithmeticNs226 k F => artinGaloisDef_216 k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def submoduleDef_316 (x : F) (n : ℕ) : Submodule k F := matrixDef_200 ((n : ℤ) • submoduleSuppDef k x)

end ArtinGaloisNs2170
