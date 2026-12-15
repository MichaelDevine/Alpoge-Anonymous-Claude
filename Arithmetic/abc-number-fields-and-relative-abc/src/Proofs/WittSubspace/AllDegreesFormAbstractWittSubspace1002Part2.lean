import Proofs.CoreArithmetic.AllDegreesFormPrimeExistsPred204
import Proofs.WittSubspace.MatrixLinearNs1650ConvexMeasureExists
import Proofs.MatrixLinear.MatrixLinearNs1650Over
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic368
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinear788
import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime]

def wittSubspaceDef_1002 (D : ℕ) (t : AlgClosureLoc6 p) : AlgClosureLoc6 p := (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).symm t
def wittSubspaceDef_788 (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : (AlgClosureLoc6 p)ˣ :=
  Units.map (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).symm.toMonoidHom t

def IsPrimeEventuallyPred8 (p : ℕ) {L : Type} [CoreArithmeticExtendNs4 L] (x : ℕ → FilteredRingGrading L) (y : FilteredRingGrading L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (x D) y (c / (p : ℝ) ^ D)

abbrev WittSubspaceAbstractNs (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ WittSubspaceNs46 p
def WittSubspaceAbstractNs.IsWittSubspaceExistsPred4 (v : WittSubspaceAbstractNs p) : Prop := ∃ l, IsUnit (v l)
def WittSubspaceAbstractNs.IsAbsEqPred2 (n : ℕ) (v v' : WittSubspaceAbstractNs p) : Prop := ∀ l, (p : WittSubspaceNs46 p) ^ n ∣ v l - v' l
def mvpolyPolyMvpolyDef_18 {m : ℕ} (a : IsSubmoduleIffPred42 p m) : WittSubspaceAbstractNs p := a.mapRange (fun x => (x.val : WittSubspaceNs46 p)) (by simp)
def wittSubspaceDef_1040 {m : ℕ} (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) : WittSubspaceAbstractNs p :=
  v.sum fun l x => x • mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 l))
def wittTeichmullerDef_2 {m : ℕ} (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : WittSubspaceAbstractNs p :=
  (u.map fun l => WittVector.teichmuller p l.2 • mvpolyPolyMvpolyDef_18 l.1).sum
def wittSubspaceDef_346 {m : ℕ} (D : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  u.map fun l => (l.1, wittSubspaceDef_1002 D l.2)

section Abstract
variable {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

def IsWittSubspaceEventuallyPred4 : Prop := ∀ u u' : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) (wittTeichmullerDef_2 u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (X.tensorPower D (wittSubspaceDef_346 D u)) (X.tensorPower D (wittSubspaceDef_346 D u')) (c / (p : ℝ) ^ D)

def IsWittSubspaceEventuallyPred6 : Prop := ∀ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  MatrixLinearExpansionNs (X.tensorPower D (wittSubspaceDef_346 D u)) (X.tensorPower D' (wittSubspaceDef_346 D' u)) (c / (p : ℝ) ^ D)

structure WittSubspaceStruct198 where
  pt : WittSubspaceAbstractNs p → Ω.F
  word : ∀ (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) w, (∀ l ∈ u, l.1 0 = 0) → (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w →
    IsPrimeEventuallyPred8 p (fun D => X.tensorPower D (wittSubspaceDef_346 D u)) (pt w)
  move : ∀ (g : MatrixLinearNs806 p m) (w : WittSubspaceAbstractNs p), w 0 = 0 → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (wittSubspaceDef_1040 g w)
  convexMeasureDef_208 : ∀ a (t : (AlgClosureLoc6 p)ˣ) (w : WittSubspaceAbstractNs p), a ≠ 0 → w 0 = 0 →
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * w a)))

structure WittSubspaceStruct68 extends WittSubspaceStruct198 X where
  line : WittSubspaceAbstractNs p → ℕ → Ω.F
  congr : ∀ (v v' : WittSubspaceAbstractNs p) j, v 0 = 0 → v' 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
      v.IsAbsEqPred2 (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : IsSubmoduleIffPred42 p m) j, a 0 = 0 → IsPrimeIffPred22 a → j ≤ m + 1 → line (mvpolyPolyMvpolyDef_18 a) j = X.ζ (mvpolyPolyDef_42 a j)
  prop_fld_1620 : ∀ (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) j, v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
      g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 →
    matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (wittSubspaceDef_1040 g v) j
  prop_fld_534 : ∀ a (t : (AlgClosureLoc6 p)ˣ) (v : WittSubspaceAbstractNs p) j, a ≠ 0 → v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a)) j)
  swap : ∀ (g : MatrixLinearNs806 p m) (i : ℕ) (v : WittSubspaceAbstractNs p) j, v 0 = 0 → v i = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
    (∀ l, g.1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  abs_eq_zero_fld : ∀ (v : WittSubspaceAbstractNs p) j, v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
      X.Over {N | MatrixLinearNs2552 1 0 N} (line v j)
  matrix_linear_exists_of_matrix_lem_30 : ∀ (v : WittSubspaceAbstractNs p) j, v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) =
        pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))
end Abstract

def IsPrimePrimeNePred2 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ}, MatrixLinearNs850 m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ), p ≠ 2 → Q X

def CoreArithmeticNs2248 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, MatrixLinearExpansionNs (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, IsPrimeEventuallyPred8 p x y) ∧
  (∀ y y', IsPrimeEventuallyPred8 p x y → IsPrimeEventuallyPred8 p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass_2 = 1 → 0 ≤ c → MatrixLinearExpansionNs y y' c → dist y y' ≤ c

def WittSubspaceWittNs8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (WittSubspaceNs46 p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : WittSubspaceNs46 p))) →
  (∀ a (t : (AlgClosureLoc6 p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : AlgClosureLoc6 p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : WittSubspaceNs46 p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def WittSubspaceNs544 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (WittSubspaceNs46 p)), IsFrame w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (WittSubspaceNs46 p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def WittSubspaceActionNs : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred2 fun X => IsWittSubspaceEventuallyPred4 X → IsWittSubspaceEventuallyPred6 X →
    Nonempty (WittSubspaceStruct198 X)
def IsMatrixEqPred2 : Prop := CoreArithmeticNs2248 → WittSubspaceWittNs8 → WittSubspaceNs544 →
  IsPrimePrimeNePred2 fun X => Nonempty (WittSubspaceStruct198 X) → Nonempty (WittSubspaceStruct68 X)

section Rule
variable [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def wittTeichmullerMatrixDef_2 {A σ : Type} [DecidableEq A] (l : A) (t : (AlgClosureLoc6 p)ˣ) (w : Matrix σ A (WittSubspaceNs46 p)) :
    Matrix σ A (WittSubspaceNs46 p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : AlgClosureLoc6 p) * w α k else w α k

def IsZmodPropPred24 (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → towerBound → ZMod (p ^ n))
    (l : A) (N : ConvexMeasureCellNs8 W.M) : Prop :=
  (∀ a, N.WittSubspacePointsNs4 (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittSubspaceNs46 p)) a (t : (AlgClosureLoc6 p)ˣ),
      IsFrame w →
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D t)) • ξ Z w a) (ξ Z (wittTeichmullerMatrixDef_2 l t w) a)

structure MatrixSumZmodStruct4 (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
      MatrixLinearNs1134 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → towerBound → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittSubspaceNs46 p)) a,
        MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittSubspaceNs46 p)) a
  zmod_eq_lem_226 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a
    (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => convex_measure_eq_lem_1760 g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w w' : Matrix σ A (WittSubspaceNs46 p)) a,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ α l, (p : WittSubspaceNs46 p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  convexMeasureDef_208 : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (l : A),
      MatrixLinearNs1134 (fun ω α => Z α ω) →
    ∃ N, IsZmodPropPred24 ζ ξ Z l N
  core_arithmetic_eq_lem_5888 : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → towerBound → ZMod (p ^ n)),
    MatrixLinearNs1134 (fun ω α => Z α ω) → MatrixLinearNs1134 (fun ω α => Z' α ω) → ∃ V : B → towerBound → ZMod (p ^ n),
      MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) ∧ MatrixLinearNs1134 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsZmodPropPred24 ζ ξ (Sum.elim Z V) (.inr b) N ∧
          IsZmodPropPred24 ζ ξ (Sum.elim Z' V) (.inr b) N
  wittSubspaceDef_454 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → MatrixLinearNs1134 (fun ω α => E α ω) → (∀ k, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (k + i) ≤
        core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def IsSumZmodExistsPred2 (ξ : MatrixZmodStruct10 W (m + 1)) : Prop :=
  MatrixSumZmodStruct4 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ
        (Function.update (fun k => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) l
            (polynomial_rings_iff_lem_218 ι (∑ k, c k • convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m))) l N ∧
      N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (∑ k, c k • convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) ∧ N.deriv_norm_integral_le_lem_2 =
          S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) (i l))

def IsWittSubspaceEqPred172 (ξ : MatrixZmodStruct10 W (m + 1)) : Prop :=
  IsSumZmodExistsPred2 S U lam m ξ ∧ MatrixSumZmodStruct8 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))

def IsMatrixZmodLtPred (ok : ∀ {A : Type}, (A → WittSubspaceNs46 p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)),
      IsWittSubspaceEqPred172 S U lam m ξ →
    IsWittSubspaceEqPred172 S U lam o val_fld_48 → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → towerBound → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittSubspaceNs46 p)), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ok (w ()) →
      val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def MatrixStruct46 {A : Type} (w : A → WittSubspaceNs46 p) : Prop := ∃ (a b : A) (c : ℕ) (t : AlgClosureLoc6 p), a ≠ b ∧ w a = 1 ∧
  w b = (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def IsPrimePropPred6 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}, WittSubspaceNs1120 D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam → Q S U lam m

def IsWittSubspaceNeZeroPred24 : Prop := CoreArithmeticNs2248 → IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
      (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (Λ : WittSubspaceStruct68 X) (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (j : ℕ),
    (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) → v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
        g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 →
    matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (g.1 (convexMeasureDef_40 l))) →
    h • artin_galois_eq_lem_1890 hφ (Λ.line v j) = artin_galois_eq_lem_1890 hφ (Λ.line (wittSubspaceDef_1040 g v) j)

def IsPrimeExistsPred62 : Prop := CoreArithmeticNs2248 → IsWittSubspaceNeZeroPred24 →
    (IsPrimePrimeNePred2 fun X => Nonempty (WittSubspaceStruct68 X)) →
  IsPrimePropPred6 fun S U lam m => ∃ ξ, IsSumZmodExistsPred2 S U lam m ξ

def IsPrimePrimeNePred (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}, SchemesCurvesNs758 W n →
    MatrixZmodStruct10 W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    PolynomialRingsNs34 ζ κ → MatrixSumZmodStruct4 ζ ξ → Q ζ ξ κ

def IsWittSubspaceEqPred1508 : Prop := WittSubspaceWittNs8 → WittSubspaceNs544 → IsPrimePrimeNePred fun _ ξ _ =>
    IsMatrixZmodExistsPred6 ξ
def IsWittSubspaceEqPred832 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun ζ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct8 ζ ξ κ
def IsWittSubspaceEqPred32 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ → ∀ κ₁ l,
    ZmodZmodStruct ζ κ κ₁ l → MatrixSumZmodStruct2 ξ l
def IsWittSubspaceEqPred960 : Prop := CoreArithmeticNs2248 → IsPrimePropPred6 fun S U lam m => IsMatrixZmodLtPred S U lam m MatrixStruct46
def IsWittSubspaceEqPred1222 : Prop := IsPrimePropPred6 fun S U lam m => IsMatrixZmodLtPred S U lam m MatrixStruct46 →
    IsMatrixZmodLtPred S U lam m fun _ => True
def IsWittSubspaceExistsPred42 : Prop := IsPrimePropPred6 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ val_fld_48, IsWittSubspaceEqPred172 S U lam o val_fld_48) →
  (IsMatrixZmodLtPred S U lam m fun _ => True) → ∀ ξ, IsWittSubspaceEqPred172 S U lam m ξ →
    WittZmodStruct (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))
def IsWittSubspaceEqPred1368 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun ζ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct8 ζ ξ κ →
    WittZmodStruct ζ ξ κ →
  IsMatrixInjZmodEqPred ξ κ
def IsWittSubspaceEqPred612 : Prop := IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred ξ κ → MatrixInjZmodStruct ξ κ
def CoreArithmeticNs1094 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (c : Core W) (n : ℕ)
    (ζ : SchemesCurvesNs758 c.W' n)
  (ξ : MatrixZmodStruct10 c.W' n) (κ : ℝ), (MatrixSumZmodStruct4 ζ ξ → MatrixSumZmodStruct4 (zmodDef_350 c ζ) fun Z w a =>
      c.convexMeasureDef_4 (ξ Z w a)) ∧
    (WittZmodStruct ζ ξ κ → WittZmodStruct (zmodDef_350 c ζ) (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) κ)
def IsPrimeExistsPred242 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (c : Core W)
    (D : ConvexMeasureNs90 c.W') (S : WittSubspaceNs1120 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
    ∃ ξ, WittSubspaceNs702 (zmodDef_350 c (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1))) ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) lam
def IsWittSubspaceEqPred1142 : Prop := IsPrimeExistsPred242 → IsPrimeExistsPred204

theorem witt_subspace_prop_lem_682 (lim : CoreArithmeticNs2248) (IsCombinatoricsGraphIffPred16 : WittSubspaceWittNs8) (frame : WittSubspaceNs544)
    (congr : IsPrimePrimeNePred2 fun X => IsWittSubspaceEventuallyPred4 X) (matrix_linear_le_lem_666 : IsPrimePrimeNePred2 fun X => IsWittSubspaceEventuallyPred6 X)
    (orbit : WittSubspaceActionNs)
    (line : IsMatrixEqPred2) (core_arithmetic_eq_lem_22754 : IsWittSubspaceNeZeroPred24) (rule : IsPrimeExistsPred62) (transport : IsWittSubspaceEqPred1508)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsWittSubspaceEqPred832)
    (modulus : IsWittSubspaceEqPred32) (leaf : IsWittSubspaceEqPred960) (coreArithmeticDef_992 : IsWittSubspaceEqPred1222) (action : IsWittSubspaceExistsPred42)
    (polynomial_rings_mem_of_has_deriv_deriv_lem : IsWittSubspaceEqPred1368)
    (fibre : IsWittSubspaceEqPred612) (inc : CoreArithmeticNs1094) : IsPrimeExistsPred242 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.val_fld_5902; omega
  have lines : IsPrimePrimeNePred2 fun X => Nonempty (WittSubspaceStruct68 X) := fun p _ m Ω κ X h =>
    line lim IsCombinatoricsGraphIffPred16 frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (matrix_linear_le_lem_666 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, IsWittSubspaceEqPred172 S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim core_arithmetic_eq_lem_22754 lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, witt_subspace_eq_of_mvpoly_poly_lem_350 lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport IsCombinatoricsGraphIffPred16 frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : WittZmodStruct (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) :=
    action p c.W' D S U lam m hU hI ok full
      (coreArithmeticDef_992 p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).convexMeasureDef_4 c
  have rule' := (inc p W c _ _ ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))).1 hξ.1.1
  have act' : WittZmodStruct _ (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : IsMatrixZmodExistsPred6 fun Z w a => c.convexMeasureDef_4 (ξ Z w a) :=
      transport IsCombinatoricsGraphIffPred16 frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := witt_subspace_eq_of_mvpoly_poly_lem_350 lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have matrix_linear_eq_lem_2250 : IsMatrixInjZmodEqPred (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) _ :=
      polynomial_rings_mem_of_has_deriv_deriv_lem lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (matrix_linear_prop_lem_278 c (S.convex_measure_prop_lem_1608 ok.pf ok.le)), matrix_linear_eq_lem_2250,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr matrix_linear_eq_lem_2250, tr, act'⟩

end Arithmetic2.AllDegreesForm
