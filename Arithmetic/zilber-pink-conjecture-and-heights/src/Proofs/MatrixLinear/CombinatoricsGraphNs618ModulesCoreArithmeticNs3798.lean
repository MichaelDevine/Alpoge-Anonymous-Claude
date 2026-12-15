module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part3
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

section Modules
variable {p m : ℕ}

abbrev CoreArithmeticNs3798 (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (IsSubmoduleIffPred42 p m)

def MatrixLinearNs1254 (N : CoreArithmeticNs3798 p m) : Prop := ∀ᶠ l in atTop, convexMeasureDef_40 l ∈ N

def MatrixLinearNs1468 (N : CoreArithmeticNs3798 p m) : Prop := N.FG ∨ MatrixLinearNs1254 N

def logDef_34 (A B : CoreArithmeticNs3798 p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def matrix_linear_eq_lem_120 (g : MatrixLinearNs806 p m) (N : CoreArithmeticNs3798 p m) : CoreArithmeticNs3798 p m := N.map g.1.toLinearMap

def mvpolyPolyDef_42 (a : IsSubmoduleIffPred42 p m) (j : ℕ) : CoreArithmeticNs3798 p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def prod_eq_lem_8 (g : MatrixLinearNs806 p m) {d : ℕ} (j : Fin d → ℕ) : CoreArithmeticNs3798 p m := ⨆ l : Fin d, mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l)

def log_eventually_lem_8 (g : MatrixLinearNs806 p m) (d : ℕ) : CoreArithmeticNs3798 p m := Submodule.span _ (MatrixLinearNs370.matrix_linear_exists_lem g '' Set.Ici d)

def hyp (g : MatrixLinearNs806 p m) (l : ℕ) : CoreArithmeticNs3798 p m := Submodule.span _ (MatrixLinearNs370.matrix_linear_exists_lem g '' {l}ᶜ)

def MatrixLinearNs30 (g : MatrixLinearNs806 p m) (N : CoreArithmeticNs3798 p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = prod_eq_lem_8 g j ∨ N = prod_eq_lem_8 g j ⊔ log_eventually_lem_8 g d)

def MatrixLinearNs2552 (g : MatrixLinearNs806 p m) (l : ℕ) (N : CoreArithmeticNs3798 p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (MatrixLinearNs1254 N ∧ MatrixLinearNs370.matrix_linear_exists_lem g l ∈ N)

def submoduleAbsZmodDef (g : MatrixLinearNs806 p m) (s : ZMod (p ^ (m + 1))) : CoreArithmeticNs3798 p m :=
  Submodule.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + s • MatrixLinearNs370.matrix_linear_exists_lem g 1, (p : ZMod (p ^ (m + 1))) • MatrixLinearNs370.matrix_linear_exists_lem g 1}

end Modules

inductive Cone {L : Type} [CoreArithmeticExtendNs4 L] (gen : Set (FilteredRingGrading L)) : FilteredRingGrading L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def PolynomialRingsNs74 {L : Type} [CoreArithmeticExtendNs4 L] (y : FilteredRingGrading L) : Prop := y.schemes_curves_eq_lem_2 = gaussianReal 0 (norm_integral_eq_of_measurable_lem y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def primeDef_210 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (a b c : M.F) (v : OnePoint (AlgClosureLoc6 p)) : M.F :=
  if v = ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) then a else if v = ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) then b else c

open Classical in
def primeDef_168 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (AlgClosureLoc6 p)) :=
  {((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), OnePoint.infty}

structure MatrixLinearNs722 (m : ℕ) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (κ : ℝ) (ζ : CoreArithmeticNs3798 p m → M.F) : Prop where
  mass : M.mass_2 = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', MatrixLinearNs1468 N → MatrixLinearNs1468 N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  prop_fld_856 : ∀ N N' : CoreArithmeticNs3798 p m, N.FG → N'.FG → tensorLiouvilleDef_126 (ζ N) (ζ N') = κ * logDef_34 (N ⊓ N') ⊥
  matrix_linear_eq_lem_1706 : ∀ N C : CoreArithmeticNs3798 p m, N.FG → MatrixLinearNs1254 C → tensorLiouvilleDef_126 (ζ N) (ζ C) = -(κ * logDef_34 N C)
  matrix_linear_eq_lem_12364 : ∀ C C' : CoreArithmeticNs3798 p m, MatrixLinearNs1254 C → MatrixLinearNs1254 C' → tensorLiouvilleDef_126 (ζ C) (ζ C') = κ * logDef_34 ⊤ (C ⊔ C')

structure MatrixLinearNs2222 (m : ℕ) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (κ : ℝ) (ζ : CoreArithmeticNs3798 p m → M.F) : Prop extends MatrixLinearNs722 m κ ζ where
  flat : ∀ g, CoreArithmeticNs488 {y | Cone (ζ '' {N | MatrixLinearNs30 g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | MatrixLinearNs30 g N}) y → PolynomialRingsNs74 y
  base : ∀ g, submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1}))) =
    submoduleDef p (primeDef_168 p) (primeDef_210 (ζ (submoduleAbsZmodDef g 0)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0 + MatrixLinearNs370.matrix_linear_exists_lem g 1})) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1})))
  zmod_fld_6 : ∀ g (s : ZMod p),
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0})) (ζ (submoduleAbsZmodDef g 1)) (ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 1}))) (linear_recurrence_le_lem p s) =
      ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g 0, MatrixLinearNs370.matrix_linear_exists_lem g 1}) ⊞₂ ζ (submoduleAbsZmodDef g s.val)

structure MatrixLinearNs850 (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) where
  act : ConvexMeasureNs826.ConvexMeasureNs1594 (MatrixLinearNs806 p m) Ω
  ζ : CoreArithmeticNs3798 p m → Ω.F
  witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs2222 m κ ζ
  zmod_eq_lem_226 : ∀ g N, MatrixLinearNs1468 N → act.convexMeasureDef_370 g (ζ N) = ζ (matrix_linear_eq_lem_120 g N)
  core_arithmetic_eq_lem_13686 : ∀ g l j, j ≤ m + 1 → ∃ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ConvexMeasureNs826.ConvexMeasureNs748 φ) (o : M.F),
    FilteredRingGrading.ConvexMeasureShiftNs (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) (ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j') ∨ MatrixLinearNs2552 g l N →
      FilteredRingGrading.WittSubspacePointsNs4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) (ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j))) o (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) (ζ N))

variable [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

structure CoreArithmeticNs168 (ζ : Heights.SchemesCurvesNs758 W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) where
  Ω : σ → ConvexMeasureNs826.{0} (AlgClosureLoc6 p)
  X : ∀ β, MatrixLinearNs850 (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170
  matrixLinearDef_900 : ∀ β, ConvexMeasureNs826.ConvexMeasureNs748 (φ β)
  matrix_linear_eq_zero_lem_1342 : ∀ β β' N N', β ≠ β' → MatrixLinearNs1468 N → MatrixLinearNs1468 N' →
    tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ β) (matrixLinearDef_900 β Unit) ((X β).ζ N)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ β') (matrixLinearDef_900 β' Unit) ((X β').ζ N')) = 0
  zmod_le_fld_2 : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ β) (matrixLinearDef_900 β Unit) ((X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0 + zmodZmodDef p (j β + 1) y • convexMeasureDef_40 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  abelianHeightsDef_790 : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ β) (matrixLinearDef_900 β Unit) ((X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure PolynomialRingsNs34 (ζ : Heights.SchemesCurvesNs758 W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, Heights.ZmodZmodStruct ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → PolynomialRingsNs74 (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)),
    (∀ β, j β < n) → MatrixLinearNs1134 (fun ω α => E α ω) → Nonempty (CoreArithmeticNs168 ζ κ j E)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
