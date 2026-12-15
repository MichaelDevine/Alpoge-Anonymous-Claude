module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1888

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def coreArithmeticDef_808 (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def coreArithmeticDef_1012 (b : ℕ) : ℕ := coreArithmeticDef_808 3 b
def IsAbelianHeightsNeZeroPred42 (b : ℕ) : ℕ := coreArithmeticDef_808 8 b
def coreArithmeticDef_1694 (b : ℕ) : ℕ := coreArithmeticDef_808 60 b
def coreArithmeticDef_286 (b : ℕ) : ℕ := coreArithmeticDef_808 4 b

def sumDef_298 (ackermannBound : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (ackermannBound (infPlaceAbsInfPlaceDef i) + coreArithmeticDef_1694 i + coreArithmeticDef_286 i + coreArithmeticDef_500 i + 100 * (i + 1) ^ 5)

def coreArithmeticDef_180 (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  coreArithmeticDef_636 (sumDef_298 ackermannBound) (fun b m => 2 * Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.wittSubspaceDef_570 infPlaceAbsInfPlaceDef monoAbsDef b m) d n

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
