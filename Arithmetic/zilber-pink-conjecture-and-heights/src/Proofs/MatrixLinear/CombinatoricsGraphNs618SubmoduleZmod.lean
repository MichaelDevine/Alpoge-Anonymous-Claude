module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

def submoduleZmodDef (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range d) fun l => if l ∈ s then convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) else G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g l))

def CombinatoricsGraphNs42 (g : MatrixLinearNs806 p j) (s : Finset ℕ) (d : ℕ) (ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : Prop :=
  MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ s ⊆ Finset.range d ∧ ComplexAnalyticNs18 = Submodule.span (ZMod p) ((fun l => zmodZmodDef_66 (matrix_linear_exists_lem g l)) '' s)

open Classical in
def zmodZmodDef_114 (G : ConvexMeasureNs1340 W j) (ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) (d : ℕ) : W.M.F :=
  if h : ∃ subsetLogPrice : MatrixLinearNs806 p j × Finset ℕ, CombinatoricsGraphNs42 subsetLogPrice.1 subsetLogPrice.2 d ComplexAnalyticNs18 then submoduleZmodDef G h.choose.1 h.choose.2 d else 0

def MatrixLinearNs2008 (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (ArtinGaloisStruct14 p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def matrixLinearDef_644 (G : ConvexMeasureNs1340 W j) (d : ℕ) : W.M.F := zmodZmodDef_114 G (MatrixLinearNs2008 p d) d

def matrixLinearDef_200 (D : ConvexMeasureNs90 W) (η l : ℝ) (g : MatrixLinearNs806 p j) (d : ℕ) : W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range d) (fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)

def matrixLinearDef_254 (D : ConvexMeasureNs90 W) (η l : ℝ) (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (φ : PolynomialRingsNs232 p) (d : ℕ) : W.M.F :=
  zmodZmodDef_114 G (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d) d ⊞₂ matrixLinearDef_200 D η l g d

open Classical in
def IsMatrixLinearExistsPred62 (D : ConvexMeasureNs90 W) (η l : ℝ) (G : ConvexMeasureNs1340 W j) (φ : PolynomialRingsNs232 p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then matrixLinearDef_254 D η l G 1 φ h.choose else 0

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
