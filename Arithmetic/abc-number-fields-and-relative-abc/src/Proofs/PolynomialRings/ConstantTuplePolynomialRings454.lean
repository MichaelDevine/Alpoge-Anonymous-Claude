import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def polynomialRingsDef_454 (i : Fin s) (v : ConvexMeasureNs106 (fun _ : ι => n)) : ConvexMeasureNs106 (absDef_140 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def polynomialRingsDef_544 (i : Fin s) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
    (absDef_140 ι κ φ n s) :=
  rename (polynomialRingsDef_454 (κ := κ) (φ := φ) n i)
def polynomialRingsDef_856 : ArtinGaloisNs1088 p (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) :=
  threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
def polynomialRingsDef_1062 (i : Fin s) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) :=
  fun l => polynomialRingsDef_856 (κ := κ) (φ := φ) (n := n) p (.inl l) - polynomialRingsDef_856 (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end Arithmetic2.ConstantTuple
