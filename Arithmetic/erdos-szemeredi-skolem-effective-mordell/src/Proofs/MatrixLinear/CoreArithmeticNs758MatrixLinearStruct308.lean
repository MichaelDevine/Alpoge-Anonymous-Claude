module
public import Proofs.MatrixLinear.CoreArithmeticNs758ConvexMeasureNs1584

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

def MatrixLinearStruct308 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (i : F.Open) (E : Fin g → F.val_fld_2828) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : ConvexMeasureNs1584 F (matrixLinearDef_4 K h), π.base = E

def IsMatrixLinearEqPred50 : Prop :=
  InjStruct24 → IsPolynomialRingsEqPred600 → IsDerivExistsPred2 → IsPolynomialRingsEqPred652 → IsSumExistsPred60 →
    IsFinrankInjLePred → IsPolynomialRingsEqPred950 → IsMvpolyPolyIdealEqPred2 → MatrixLinearStruct308

def MatrixLinearStruct182 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (matrixLinearDef_4 K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (matrixLinearDef_4 K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      IsPolynomialRingsMemPred32 (matrixLinearDef_4 K h) L F.coord

def IsMatrixLinearEqPred904 : Prop := InjStruct24 → IsPolynomialRingsEqPred600 → MatrixLinearStruct182

def IdealStruct22 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def IsMatrixLinearEqPred388 : Prop := InjStruct24 → IdealStruct22

def MatrixLinearStruct248 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def IsMatrixLinearEqPred160 : Prop := IdealStruct22 → MatrixLinearStruct248

def MatrixLinearStruct362 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B), IsMatrixLinearEqPred966 F B T → ∃ 𝒟 : MatrixLinearStruct340 F B T, π.CombinatoricsGraphNs192 𝒟

def IsMatrixLinearEqPred1670 : Prop :=
  IsSchemesCurvesIffPred48 → IsSchemesCurvesNeZeroPred8 → IsSchemesCurvesExistsPred162 → IsMvpolyPolyIdealLtPred20 → MatrixLinearStruct362

def MatrixLinearStruct200 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T), IsMatrixLinearEqPred966 F B T → π.CombinatoricsGraphNs192 𝒟 →
      ∃ μ : MatrixLinearStruct138 𝒟, π.IsSumProdEqPred μ

def MatrixLinearStruct134 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T) (μ : MatrixLinearStruct138 𝒟), IsMatrixLinearEqPred966 F B T →
    π.CombinatoricsGraphNs192 𝒟 → π.IsSumProdEqPred μ → μ.MatrixLinearNs30

def IsMatrixLinearEqPred952 : Prop := IsInjSumEqPred → MatrixLinearStruct134

def MatrixLinearStruct76 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T) (μ : MatrixLinearStruct138 𝒟),
    π.CombinatoricsGraphNs192 𝒟 → π.IsSumProdEqPred μ → ∀ (s : abs_exists_lem_108 B F.coord F.order)
      (z : 𝒟.submoduleDef_2 F.order), (z : T ⊗[B] convexMeasureDef_208 B F.coord) =
        (1 : T) ⊗ₜ[B] polynomialRingsDef_474 B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.schemesCurvesDef_20 z) = algebraMap B T (π.form l
        ⟨_, π.prop_fld_930.matrix_linear_mem_lem_2180 F.witt_subspace_ne_zero_lem_272 E j F.origin s.2⟩)

def IsMatrixLinearEqPred488 : Prop := IsInjSumEqPred → MatrixLinearStruct76

def MatrixLinearStruct140 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T) (μ : MatrixLinearStruct138 𝒟), IsMatrixLinearEqPred966 F B T →
    π.CombinatoricsGraphNs192 𝒟 → π.IsSumProdEqPred μ → μ.TensorLiouvilleNs20 F.rank

def IsMatrixLinearEqPred1200 : Prop := MatrixLinearStruct76 → MatrixLinearStruct140

def MatrixLinearStruct272 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : ConvexMeasureNs1584 F B) (𝒟 : MatrixLinearStruct340 F B T) (μ : MatrixLinearStruct138 𝒟), IsMatrixLinearEqPred966 F B T →
    π.CombinatoricsGraphNs192 𝒟 → π.IsSumProdEqPred μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.schemes_curves_prop_lem_1272 : A) ≠ 0 → (∃ e : 𝒟.artin_galois_eq_lem_7100 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.val_fld_466,
          LinearIndependent A fun b => μ.mvpolyPolyCoeffDef x (𝒟.schemesCurvesDef_20 (μ.func (β b)))

def IsMatrixLinearEqPred1280 : Prop := MatrixLinearStruct76 → IsPolynomialRingsExistsPred88 → MatrixLinearStruct272

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
