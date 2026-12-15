import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2
import Proofs.WittSubspace.WittSubspaceNs702MatrixLinearNs892
import Proofs.WittSubspace.AllDegreesFormPeriodicWittSubspaceLe

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def matrixZmodDef_6 (y : WittSubspaceNs46 p) : Matrix Unit Bool (WittSubspaceNs46 p) := Matrix.of fun _ b => if b then y else 1

def zmodZmodDef_158 (Z X : towerBound → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → towerBound → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def IsWittTeichmullerZmodEqPred2 (ξ : MatrixZmodStruct10 W n) (V : Bool → towerBound → ZMod (p ^ n))
    (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (AlgClosureLoc6 p)ˣ) (y : WittSubspaceNs46 p) (a : Unit × Fin n → ℝ≥0),
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((L z).tor p D (wittSubspaceDef_788 D t)) • ξ V (matrixZmodDef_6 y) a)
      (ξ V (matrixZmodDef_6 ((z.val : WittSubspaceNs46 p) + WittVector.teichmuller p ((t⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) *
          (y - (z.val : WittSubspaceNs46 p)))) a)

def IsWittTeichmullerZmodEqPred (ξ : MatrixZmodStruct10 W n) (V : Bool → towerBound → ZMod (p ^ n))
    (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : AlgClosureLoc6 p) (y : WittSubspaceNs46 p) (a : Unit × Fin n → ℝ≥0),
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (wittZmodDef L D w (wittSubspaceDef_1002 D t)) • ξ V (matrixZmodDef_6 y) a)
      (ξ V (matrixZmodDef_6 (y + WittVector.teichmuller p t * (w.val : WittSubspaceNs46 p))) a)

def IsWittEventuallyPred {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p))
      (X : MatrixLinearNs850 o Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), IsWittSubspaceEqPred172 S U lam o ξ →
    (∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) → ∀ z : WittSubspaceNs46 p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : WittSubspaceNs46 p, (WittVector.frobenius)^[D + o] x = z →
        MatrixLinearExpansionNs (convexMeasureDef_274 (coeffZmodWittDef (fun y => (X.CombinatoricsGraphNs350 y).map hφ) D x) • ((X.CombinatoricsGraphNs350 0).map hφ).up)
          (ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0) (matrixZmodDef_6 z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def WittSubspaceRuleNs2 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)),
      IsWittSubspaceEqPred172 S U lam m ξ →
    IsWittSubspaceEqPred172 S U lam o val_fld_48 → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → towerBound → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittSubspaceNs46 p)), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
      (∀ k, ∃ r : ℤ, (p : WittSubspaceNs46 p) ^ (o + 1) ∣ w () k - r) →
      val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def IsZmodLePred6 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (AlgClosureLoc6 p)ˣ) (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1)))
      (N N' : ConvexMeasureCellNs8 W.M), c ≤ o →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) → N.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      MatrixLinearExpansionNs (convexMeasureDef_274 (N'.tor p D (wittSubspaceDef_788 D t⁻¹)) •
          S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω =>
              MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))
        (convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D t)) •
          S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω =>
              MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))
        (C / (p : ℝ) ^ D)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def matrixDef_364 {A : Type} (r : A → WittSubspaceNs46 p) : Matrix Unit A (WittSubspaceNs46 p) := Matrix.of fun _ => r

def wittTeichmullerSumDef {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → AlgClosureLoc6 p) : A →
    WittSubspaceNs46 p :=
  ∑ l, Pi.single (k l) ((p : WittSubspaceNs46 p) ^ c l * WittVector.teichmuller p (t l))

def zmodDef_390 (ξ : MatrixZmodStruct10 W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → towerBound → ZMod (p ^ n)) (V : N × L → towerBound → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → AlgClosureLoc6 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (matrixDef_364 (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixDef_364 (Sum.elim (Pi.single (k l) ((p : WittSubspaceNs46 p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def WittSubspaceFramesNs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
      (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → towerBound → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → AlgClosureLoc6 p) (j : Fin n),
      MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) → IsFrame (matrixDef_364 (wittTeichmullerSumDef k c t)) →
      dist (ξ Z (matrixDef_364 (wittTeichmullerSumDef k c t)) (Pi.single ((), j) 1))
          (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • zmodDef_390 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def IsZmodExistsPred16 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ)
    (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))), IsWittSubspaceEqPred172 S U lam m ξ → IsWittSubspaceEqPred172 S U lam o val_fld_48 →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    (∃ I : Finset CombinatoricsGraphNs16, IsCoreArithmeticIffPred60 p m ι 1 ∉ I ∧ DependsOn IsArtinGaloisEqPred2082 (I : Set CombinatoricsGraphNs16)) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    (∃ N : ConvexMeasureCellNs8 W.M, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ
        (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0) true N ∧
      N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) ∧ N.deriv_norm_integral_le_lem_2 =
          S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1)) ∧
    ∃ N' : ConvexMeasureCellNs8 W.M, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) val_fld_48
        (fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω)) false N' ∧
      N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) ∧ N'.deriv_norm_integral_le_lem_2 =
          S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0)

def CoreArithmeticNs1504 : Prop := IsMatrixPrimeZmodEqPred → MatrixLinearNs892 → IsZmodExistsPred16

def IsZmodExistsPred8 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ)
    (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))) (c : ℕ) (t : AlgClosureLoc6 p), IsWittSubspaceEqPred172 S U lam m ξ →
             IsWittSubspaceEqPred172 S U lam o val_fld_48 →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    (∃ I : Finset CombinatoricsGraphNs16, IsCoreArithmeticIffPred60 p m ι 1 ∉ I ∧ DependsOn IsArtinGaloisEqPred2082 (I : Set CombinatoricsGraphNs16)) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    val_fld_48 (fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω))
             (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0)
          (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def IsWittSubspaceEqPred1100 : Prop := CoreArithmeticNs2248 → WittSubspaceRuleNs2 → IsZmodExistsPred16 → IsZmodLePred6 →
    IsZmodExistsPred8

def WittSubspaceNs1150 : Prop := IsZmodExistsPred8 → IsPrimePropPred6 fun S U lam m =>
    IsMatrixZmodLtPred S U lam m MatrixStruct46

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def CoreArithmeticNs1026 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : ConvexMeasureCellNs8 W.M),
    N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) → N.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    FilteredRingGrading.ConvexMeasureNs1104 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.deriv_norm_integral_le_lem_2 else N'.deriv_norm_integral_le_lem_2)

def IsZmodLePred8 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1)))
      (N N' : ConvexMeasureCellNs8 W.M), c ≤ o →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) → N.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    FilteredRingGrading.WittSubspacePointsNs4 (N'.up ⊞₂ N.up) (N'.deriv_norm_integral_le_lem_2 ⊞₂ N.deriv_norm_integral_le_lem_2)
      (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω =>
          MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))

def MatrixLinearNs1038 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1)))
      (N' : ConvexMeasureCellNs8 W.M), c ≤ o →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 =
        S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.WittSubspaceNs26 p D c'
      (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω =>
          MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

namespace ConvexMeasureNs1994
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_prop_lem_1048 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : ConvexMeasureCellNs8 M}
    (hC : FilteredRingGrading.ConvexMeasureNs1104 (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.deriv_norm_integral_le_lem_2 else N₁.deriv_norm_integral_le_lem_2))
    {y : M.F} (hk : FilteredRingGrading.WittSubspacePointsNs4 (N₁.up ⊞₂ N₂.up) (N₁.deriv_norm_integral_le_lem_2 ⊞₂ N₂.deriv_norm_integral_le_lem_2) y) {c : ℝ} (hF : N₁.WittSubspaceNs26 p D c y)
    (t : Kˣ) :
    MatrixLinearExpansionNs (convexMeasureDef_274 (N₁.tor p D t⁻¹) • y) (convexMeasureDef_274 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.convex_measure_eq_lem_7418
  have H₁ : ConvexMeasureCellNs2 C fun q => q false :=
    ⟨measurable_pi_apply _, ConvexMeasureNs2146.convex_measure_prop_of_measurable_abs_lem_2 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : ConvexMeasureCellNs2 C fun q => q true :=
    ⟨measurable_pi_apply _, ConvexMeasureNs2146.convex_measure_prop_of_measurable_abs_lem_2 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : IsAbsLePred24 H₁ = N₁ := convex_measure_eq_of_abs_lem_16 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : IsAbsLePred24 H₂ = N₂ := convex_measure_eq_of_abs_lem_16 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (IsAbsLePred24 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.core_arithmetic_eq_of_matrix_lem_476 _ = C.core_arithmetic_eq_of_matrix_lem_476 _ ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 _
    rw [← C.convex_measure_eq_lem_2026]
    exact congrArg C.core_arithmetic_eq_of_matrix_lem_476 eL
  have deriv_norm_integral_le_lem_2 : (IsAbsLePred24 (H₁.add H₂)).deriv_norm_integral_le_lem_2 = N₁.deriv_norm_integral_le_lem_2 ⊞₂ N₂.deriv_norm_integral_le_lem_2 := by
    rw [← e₁, ← e₂]
    show C.core_arithmetic_eq_of_matrix_lem_476 _ = C.core_arithmetic_eq_of_matrix_lem_476 _ ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 _
    rw [← C.convex_measure_eq_lem_2026, ← neg_add]
    exact congrArg (fun f => C.core_arithmetic_eq_of_matrix_lem_476 (-f)) eL
  have polynomial_rings_prop_lem_2038 : (IsAbsLePred24 (H₁.add H₂)).WittSubspacePointsNs4 y := by
    show FilteredRingGrading.WittSubspacePointsNs4 _ _ y
    rw [up, deriv_norm_integral_le_lem_2]
    exact hk
  have F₀ : (IsAbsLePred24 (H₁.add H₂)).WittSubspaceNs26 p D 0 y := ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_le_lem_2492 polynomial_rings_prop_lem_2038
  have F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y := e₁ ▸ hF
  have F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := convex_measure_eq_lem_6148 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [convex_measure_eq_lem_5126 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : convexMeasureDef_274 ((IsAbsLePred24 (H₁.add H₂)).tor p D t) • y = y :=
    convex_measure_eq_lem_7458 fun a => by rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]; exact ConvexMeasureCellNs8.convex_measure_iff_lem_206 (polynomial_rings_prop_lem_2038 a) _
  have sum_ne_zero_of_abs_lem := convex_measure_prop_lem_1734 H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at sum_ne_zero_of_abs_lem
  have := sum_ne_zero_of_abs_lem.symm.smul (convexMeasureDef_274 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end ConvexMeasureNs1994
end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_8852 (comm : CoreArithmeticNs1026) (polynomial_rings_prop_lem_2038 : IsZmodLePred8) (coreArithmeticDef_826 : MatrixLinearNs1038) :
    IsZmodLePred6 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t IsArtinGaloisEqPred2082 N N' hc h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  obtain ⟨c', hc'⟩ := coreArithmeticDef_826 p W Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N' hc h_step_hyp_26672 hunif h_le_hyp_6818 h_step_hyp_33090
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  have hk := polynomial_rings_prop_lem_2038 p W Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N N' hc h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : wittSubspaceDef_788 D t⁻¹ = (wittSubspaceDef_788 D t)⁻¹ := by simp [wittSubspaceDef_788]
  rw [e]
  exact ConvexMeasureNs1994.convex_measure_prop_lem_1048 (Fact.out : p.Prime).ne_zero hC hk hD (wittSubspaceDef_788 D t)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_3770 (polynomial_rings_eq_lem_4394 : WittSubspaceRuleNs2) (levels : CoreArithmeticNs1504)
    (comm : CoreArithmeticNs1026)
    (polynomial_rings_prop_lem_2038 : IsZmodLePred8) (coreArithmeticDef_826 : MatrixLinearNs1038) (core_arithmetic_prop_lem_3652 : IsWittSubspaceEqPred1100)
    (standard : WittSubspaceNs1150)
    (move : IsMatrixPrimeZmodEqPred) (matrix_linear_eq_lem_934 : MatrixLinearNs892) : IsWittSubspaceEqPred960 :=
  fun lim => standard (core_arithmetic_prop_lem_3652 lim polynomial_rings_eq_lem_4394 (levels move matrix_linear_eq_lem_934) (core_arithmetic_eq_lem_8852 comm polynomial_rings_prop_lem_2038 coreArithmeticDef_826))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end
