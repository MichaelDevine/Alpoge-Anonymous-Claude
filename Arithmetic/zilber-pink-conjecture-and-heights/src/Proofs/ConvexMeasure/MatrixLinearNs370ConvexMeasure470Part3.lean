module

public import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart4
public import Proofs.TensorLiouville.MatrixLinearNs370ConvexMeasureNs1540Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (core_arithmetic_eq_of_matrix_lem_476)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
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

def convexMeasureDef_470 : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def convexMeasureDef_400 : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev IsSubmoduleIffPred42 (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev MatrixLinearNs806 (p j : ℕ) := MatrixLinearDigitsNs (ZMod (p ^ (j + 1)))
abbrev artinGaloisDef_1418 (a : IsSubmoduleIffPred42 p j) : towerBound → ZMod (p ^ (j + 1)) := sum_eq_lem_32 _ convexMeasureDef_470 a
abbrev convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p j := Finsupp.single l 1
abbrev matrix_linear_exists_lem (g : MatrixLinearNs806 p j) (l : ℕ) : IsSubmoduleIffPred42 p j := g.1 (convexMeasureDef_40 l)
def convexMeasureDef_594 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : WittSubspaceNs122 := ⟨rho _ ι g, {val_iff_lem_8 (p ^ (j + 1)) (ι l)}⟩
def ConvexMeasureNs86 (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) : W.M.F :=
  core_arithmetic_prop_lem_1546 β.support fun l => core_arithmetic_eq_of_matrix_lem_476 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) (β l)
def convexMeasureDef_164 (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (s : Finset ℕ) : W.M.F :=
  core_arithmetic_prop_lem_1546 s fun l => G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g l))
def convexMeasureDef_100 (G : ConvexMeasureNs1340 W j) (d : ℕ) : W.M.F := convexMeasureDef_164 G 1 (Finset.range d)
def IsConvexMeasureLtPred28 (p j d : ℕ) (σ : convexMeasureDef_312) : Prop :=
  Renaming σ.1 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d ∪ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d) ∧ ∀ l < d,
    convex_measure_eq_lem_1760 σ (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l)) =
      (fun ω => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l) ω + artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l) ω) ∧
    convex_measure_eq_lem_1760 σ (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l)) = artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l)
def IsConvexMeasureExistsPred38 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, ConvexMeasureConeNs26 I u ∧ ∀ l, val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_400 l) ∉ I
def MatrixLinearNs1824 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, ConvexMeasureConeNs26 I u ∧ ∀ l, val_iff_lem_8 (p ^ (j + 1)) l ∉ I
def IsConvexMeasureExistsPred126 (p j : ℕ) {Δ : Type} (Z : towerBound → Δ) : Prop :=
  ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ ∀ l, val_iff_lem_8 (p ^ (j + 1)) l ∉ I
def IsConvexMeasureEqPred (d : ℕ) (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  IsConvexMeasureExistsPred38 p j u ∧
    FilteredRingGrading.WittSubspacePointsNs4 ((WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)).top W) (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) u ∧
    ∀ σ, IsConvexMeasureLtPred28 p j d σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β
def MatrixLinearNs606 (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, IsConvexMeasureEqPred d g β u ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β)
def IsAbsExistsPred384 (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) : Set W.M.F := closure {u | ∃ β, MatrixLinearNs606 G g β u}
theorem convex_measure_eq_lem_5406 (W : primeZmodDef_40 p) (j : ℕ) :
    ∃ a : ConvexMeasureNs1594 (MatrixLinearNs806 p j) W.M, ∀ g y, a.convexMeasureDef_370 g y = rho _ convexMeasureDef_470 g • y :=
  ⟨⟨W.act.tensorLiouvilleDef_10 _, fun _ => W.prop_fld_1460 _⟩, fun _ _ => rfl⟩
def convexMeasureDef_540 (W : primeZmodDef_40 p) (j : ℕ) : ConvexMeasureNs1594 (MatrixLinearNs806 p j) W.M := (convex_measure_eq_lem_5406 W j).choose
theorem convex_measure_eq_lem_3716 (g : MatrixLinearNs806 p j) (y : W.M.F) : (convexMeasureDef_540 W j).convexMeasureDef_370 g y = rho _ convexMeasureDef_470 g • y :=
  (convex_measure_eq_lem_5406 W j).choose_spec g y
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
