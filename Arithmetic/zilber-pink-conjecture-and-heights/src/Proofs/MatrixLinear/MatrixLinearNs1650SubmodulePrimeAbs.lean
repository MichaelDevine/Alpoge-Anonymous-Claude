module
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650

def submodulePrimeAbsDef (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : ArtinGaloisNs1088 (ZMod (p ^ n))) : WittSubspaceNs1048.ArtinGaloisNs1088 p (Fin 7) K :=
  WittSubspaceNs1048.wittDef_82 p K fun l => ((z l).val : ℤ)

def submoduleAbsDef_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    CoreArithmeticNs2806 (ArtinGaloisNs1088 (ZMod (p ^ n))) → Submodule K (WittSubspaceNs1048.SubmoduleStruct50 p (WittSubspaceNs1048.wittSubspaceDef_1006 n) K N)
  | .t z T θ => WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem p (WittSubspaceNs1048.wittSubspaceDef_1006 n) K N (WittSubspaceNs1048.submoduleDef_36 (WittSubspaceNs1048.wittSubspaceDef_1006 n) K (submodulePrimeAbsDef p K z) (WittSubspaceNs1048.wittSubspaceDef_564 T) (θ * N))
  | .c ω γ => WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem p (WittSubspaceNs1048.wittSubspaceDef_1006 n) K N (WittSubspaceNs1048.IsSubmoduleAbsLtPred2 p (WittSubspaceNs1048.wittSubspaceDef_1006 n) K (fun l => (ω l : ℝ)) (γ * N))

def finrankSubmoduleDef_6 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def finrankDef_10 : primeZmodDef_28 := fun p _ n N x y =>
  finrankSubmoduleDef_6 (x.eval (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) n N)) (y.eval (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) n N)) /
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (WittSubspaceNs1048.SubmoduleStruct50 p (WittSubspaceNs1048.wittSubspaceDef_1006 n) (MatrixLinearNs370.AlgClosureLoc6 p) N)

end PlacedTensorLiouville.MatrixLinearNs1650
