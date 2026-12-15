import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIff
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.MatrixLinear.WittSubspaceNs1048ArtinGaloisNe

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

abbrev matrixLinearDef_1212 (r m : ℕ) : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℕ := fun _ => m + 1

abbrev primeDef_132 (d r m : ℕ) : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d → ℕ := fun _ => m + 1

section SchemesCurvesNs112

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def submoduleDef_218 : ArtinGaloisNs1088 p (Fin 7) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) :=
  fun j => aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) (Arithmetic2.WittSubspaceNs70.rel r j)

def submoduleDef_154 : ArtinGaloisNs1088 p (Fin 7 × Fin d) (CoreArithmeticNs16 K (primeDef_132 d r m)) :=
  fun x => aeval (fun y => threeSiteGhzOrWittVar p (primeDef_132 d r m) K (y, x.2)) (Arithmetic2.WittSubspaceNs70.rel r x.1)

def submoduleDef_166 (k : ℕ) : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) :=
  Arithmetic2.submoduleAbsDef_20 p K (m + 1) k (submoduleDef_218 p K r m)

def submoduleDef_300 (k : ℕ) : Submodule K (CoreArithmeticNs16 K (primeDef_132 d r m)) :=
  Arithmetic2.submoduleAbsDef_20 p K (m + 1) k (submoduleDef_154 p K d r m)

def matrixLinearDef_244 (i : Fin d) : CoreArithmeticNs16 K (matrixLinearDef_1212 r m) →ₐ[K] CoreArithmeticNs16 K (primeDef_132 d r m) :=
  ev (p := p) K (matrixLinearDef_1212 r m) (fun y => threeSiteGhzOrWittVar p (primeDef_132 d r m) K (y, i))

def matrixLinearDef_1490 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
      Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20,
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
            Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104]

def mvpolyPolyDef_668 (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) : CoreArithmeticNs16 K (matrixLinearDef_1212 r m) := IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K (X y)

end SchemesCurvesNs112

section WittSubspaceWeightsNs4

variable (K : Type) [Field K] (d r : ℕ)

def mvpolyPolyMvpolyDef_128 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d)
    K :=
  aeval ![X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i), X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) - X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i)] h

def mvpolyPolyDef_1026 (κ : ℕ) (i : Fin d) : ℕ := Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ ((i : ℕ) + 1)

def matrixLinearDef_94 (κ δ : ℕ) (i : Fin d) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
  X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ δ * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) ^ mvpolyPolyDef_1026 d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i')) ^ mvpolyPolyDef_1026 d κ i

def IsMvpolyPolyProdLePred (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvpolyPolyMvpolyDef_128 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), matrixLinearDef_94 K d r κ δ i

def mvpolyPolyProdDef_60 (j : Fin 7) (i : Fin d) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (Arithmetic2.WittSubspaceNs70.rel r j))

end WittSubspaceWeightsNs4

def matrixLinearDef_1140 (r s l m : ℕ) : ℕ := Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * ((r - 1) * l - s * r)

def matrixLinearDef_686 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s))

def sumDef_178 (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, mvpolyPolyDef_1026 d κ i'

def mvpolyPolyDef_662 (d κ : ℕ) (i : Fin d) : ℕ := mvpolyPolyDef_1026 d κ i

section CoreArithmeticNs502

def mvpolyPolyDef_336 (r : ℕ) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ :=
  Arithmetic2.WittSubspaceNs70.tensorPower r 0 * (Arithmetic2.WittSubspaceNs70.tensorPower r 2 * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 1) + X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * Arithmetic2.WittSubspaceNs70.tensorPower r
      1 * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 2))

def mvpolyPolyPrimeDef_26 (r : ℕ) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ :=
  Arithmetic2.WittSubspaceNs70.tensorPower r 1 * (Arithmetic2.WittSubspaceNs70.tensorPower r 2 * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 0) - X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * Arithmetic2.WittSubspaceNs70.tensorPower
      r 0 * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def core_arithmetic_eq_lem_8322 : CoreArithmeticNs16 K (matrixLinearDef_1212 r m) →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_1212 r m) :=
  ev (p := p) K (matrixLinearDef_1212 r m) fun y =>
    if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 then
      threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)
              (mvpolyPolyDef_336 r)
    else if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then
      threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)
              (mvpolyPolyPrimeDef_26 r)
    else threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y

def matrixLinearDef_332 : CoreArithmeticNs16 K (matrixLinearDef_1212 r m) →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_1212 r m) :=
  ev (p := p) K (matrixLinearDef_1212 r m) fun y =>
    if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 then
      threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)
              (mvpolyPolyDef_336 r)
    else if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then
      threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)
              (mvpolyPolyPrimeDef_26 r)
    else threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y

end CoreArithmeticNs502

def matrixLinearDef_1126 {r m : ℕ} (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) : ConvexMeasureNs106 (matrixLinearDef_1212 r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def WittSubspaceNs324 (p r s l m : ℕ) (a : CombinatoricsGraphNs4 (matrixLinearDef_1212 r m)) : Prop :=
  1 ≤ deg_ne_lem p (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.ex r j →
      (PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.ex r j - 1) * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1))) * p ^ m ≤
        a (matrixLinearDef_1126 (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j))

def primeDef_114 (r s l m : ℕ) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) : ℝ :=
  τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 * ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 *
      ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) +
    τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 *
        ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ)

def wittMvpolyDef_22 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) :
    Set (CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) :=
  {Q | Q ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)
        {mvpolyPolyDef_668 p _ r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred ^ (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l - (2 * s + 1)))} ⊔
        submoduleDef_166 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k) *
      IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (matrixLinearDef_686 r s l m) ∧
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (matrixLinearDef_686 r s l m) ∧
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ τ (primeDef_114 r s l m τ)}

end ExplicitBounds.CoreArithmeticNs1312
