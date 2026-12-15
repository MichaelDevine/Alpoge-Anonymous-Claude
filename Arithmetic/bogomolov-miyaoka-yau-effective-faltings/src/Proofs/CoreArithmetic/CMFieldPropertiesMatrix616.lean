import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2

open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.E.ConstantFamily Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

section ConvexMeasureNs1754
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixDef_616 (dep : ι → ℕ) (y : ι → WittSubspaceNs46 p) : Matrix (G.MatrixLinearNs1586 dep) (G.MatrixLinearNs1586 dep) (WittSubspaceNs46 p) :=
  Matrix.of (G.matrix_linear_exists_lem dep y fun a => Pi.single a 1)

def coreArithmeticDef_1600 (dep : ι → ℕ) : G.MatrixLinearNs1586 dep → G.MatrixLinearNs1586 dep → WittSubspaceNs46 p := fun a => Pi.single a 1
end ConvexMeasureNs1754

def WittSubspaceNs898 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittSubspaceNs46 p) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p),
    IsFrame (matrixDef_616 dep y) ∧ Matrix.of (G.matrix_linear_exists_lem dep y w) = matrixDef_616 dep y * Matrix.of w

def TendstoStruct : Prop := ∀ {α L : Type} [CoreArithmeticExtendNs4 L] (x : ArtinGaloisJoinNs α) (f : α → FilteredRingGrading L) (b : α → ℝ),
  Tendsto (fun ε => ConvexMeasureNs2062.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (ConvexMeasureNs2062.val (x.eval fun a => (f a).step (b a))))

def CoreArithmeticNs1104 : Prop := ∀ {α L : Type} [CoreArithmeticExtendNs4 L] (x : ArtinGaloisJoinNs α) (f g : α → FilteredRingGrading L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, ConvexMeasureNs2062.val (Θ u) = ConvexMeasureNs2062.val u) ∧
    x.CoreArithmeticNs186 fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  ConvexMeasureNs2062.val (x.eval fun a => (f a).step (b a)) = ConvexMeasureNs2062.val (x.eval fun a => (g a).step (b a))

def CoreArithmeticNs3604 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
  (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → towerBound → ZMod (p ^ n)) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) (σ : ℝ) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → WittSubspaceNs46 p))),
    WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame (Matrix.of w) →
    ∃ E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧
      ConvexMeasureNs2062.val (x.eval (matrixDef_172 ξ Z w σ)) = ConvexMeasureNs2062.val (x.eval (matrixDef_172 ξ E (coreArithmeticDef_1600 dep) σ))

def IsPrimeZmodEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
  (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)) (σ : ℝ) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → WittSubspaceNs46 p))),
    WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => E α ω) → MatrixLinearNs1134 (fun ω α => E' α ω) →
    ConvexMeasureNs2062.val (x.eval (matrixDef_172 ξ E (coreArithmeticDef_1600 dep) σ)) = ConvexMeasureNs2062.val (x.eval (matrixDef_172 ξ E' (coreArithmeticDef_1600 dep) σ))

end Arithmetic2.AllDegreesForm.CMFieldProperties
