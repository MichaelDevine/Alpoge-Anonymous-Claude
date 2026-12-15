module

public import Proofs.WittSubspace.WittSubspaceNs702WittTeichmullerPrimePart2
public import Proofs.CoreArithmetic.WittSubspaceNs702MatrixLinearNs892Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs12AbsEqPred40Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def MatrixLinearNs2168 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (Λ : WittSubspaceStruct68 X) (s : MatrixLinearNs806 p m) (i : ℕ)
  (v : WittSubspaceAbstractNs p) (j : ℕ), IsCoreArithmeticEqPred504 s i → v 0 = 0 → v i = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
  X.Over {N | MatrixLinearNs2552 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 i) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 i)) =
      X.a s • Λ.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 i))

def CoreArithmeticNs2334 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : MatrixLinearNs806 p m, IsCoreArithmeticEqPred504 s i

def WittSubspaceNs1106 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (i : ℕ), v 0 = 0 →
  g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → v.IsWittSubspaceExistsPred4 →
  (wittSubspaceDef_1040 g v) 0 = 0 ∧ (wittSubspaceDef_1040 g v).IsWittSubspaceExistsPred4 ∧ ((∀ l, v l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0) → (wittSubspaceDef_1040 g v) i = 0) ∧
    ∀ c : WittSubspaceNs46 p, wittSubspaceDef_1040 g (c • v) = c • wittSubspaceDef_1040 g v

def CoreArithmeticNs2404 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : SchemesCurvesNs400) (L : Finset ℕ),
  ∃ i ∉ L, convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i) ∧ ∀ x : W.M.F, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} x → h • x = x

def CoreArithmeticNs536 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) ∧
      MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)))

def IsPrimeLePred110 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : SchemesCurvesNs400) (a a' : IsSubmoduleIffPred42 p m) (j : ℕ), IsPrimeIffPred22 a → IsPrimeIffPred22 a' → j ≤ m + 1 → convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι a) = polynomial_rings_iff_lem_218 ι a' →
    h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a j) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a' j)

def IsPrimeZmodExistsPred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittSubspaceAbstractNs p),
  ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • convexMeasureDef_40 k) ∧
    (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w

def CoreArithmeticNs2452 : Prop := IsWittTeichmullerPrimeExistsPred2 → IsPrimeZmodExistsPred20

def MatrixLinearNs2758 : Prop := MatrixLinearNs892 → IsPrimeLePred110 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ)
  (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
  ∀ (h : SchemesCurvesNs400) (g s : MatrixLinearNs806 p m) (i E : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)), IsCoreArithmeticEqPred504 s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι l.1) = polynomial_rings_iff_lem_218 ι (g.1 l.1)) →
    convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i) → (∀ x : W.M.F, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} x → h • x = x) →
    h • artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E u) = artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (u.map fun l => (g.1 l.1, l.2)))

def CoreArithmeticNs1596 : Prop := CoreArithmeticNs2248 → IsPrimeZmodExistsPred20 → MatrixLinearNs2758 → MatrixLinearNs892 → IsPrimeLePred110 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ)
  (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
  ∀ (O : WittSubspaceStruct198 X) (h : SchemesCurvesNs400) (g s : MatrixLinearNs806 p m) (i : ℕ) (w : WittSubspaceAbstractNs p), IsCoreArithmeticEqPred504 s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (g.1 (convexMeasureDef_40 l))) →
    convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i) → (∀ x : W.M.F, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} x → h • x = x) →
    h • artin_galois_eq_lem_1890 hφ (X.a s • O.pt w) = artin_galois_eq_lem_1890 hφ (X.a s • O.pt (wittSubspaceDef_1040 g w))

def CoreArithmeticNs668 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ)
  (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : ConvexMeasureCellNs8 W.M), X.Over {N | MatrixLinearNs2552 1 i N} y → MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.up →
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.deriv_norm_integral_le_lem_2 → n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 hφ y)

def IsPrimeEqPred120 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (h : SchemesCurvesNs400),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : ConvexMeasureCellNs8 W.M) (x : W.M.F), h • n.up = n.up → h • n.deriv_norm_integral_le_lem_2 = n.deriv_norm_integral_le_lem_2 → n.WittSubspacePointsNs4 x → n.WittSubspacePointsNs4 (h • x)

def CoreArithmeticNs3378 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : ConvexMeasureCellNs8 W.M, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.up → MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.deriv_norm_integral_le_lem_2 →
      n.WittSubspacePointsNs4 x ∧ n.WittSubspacePointsNs4 y) →
    (x ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) =
      (y ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) → x = y

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
