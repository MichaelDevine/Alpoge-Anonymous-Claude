module
public import Proofs.WittSubspace.MatrixLinearNs2836LawsCoreArithmeticNs2822
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearNs2852

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806

open MvPolynomial MatrixLinearNs24 Matrix Arithmetic2.MatrixLinearNs88 CoreArithmeticNs758

def polynomialRingsDef_614 {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : ConvexMeasureNs1584 F B) (ι : E → F.val_fld_2828) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.mvpolyPolyIdealDef a)

def MatrixDetStruct28 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : ConvexMeasureNs1584 F B), 0 < g → ∀ I : Fin g → F.val_fld_2828,
      (Matrix.of fun i a => polynomialRingsDef_614 π id (I i) a).det = algebraMap R B (F.minor I)

def PolynomialRingsStruct116 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : ConvexMeasureNs1584 F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.schemesCurvesDef_726 f).part i b)

def IsPolynomialRingsExistsPred258 : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : MatrixLinearNs1642 R K g) (ι : E → F.val_fld_2828) (Λ : CoreArithmeticNs2822 R E Θ g) (k : Type) [Field k]
    (ρ : F.MatrixLinearNs112 k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : MatrixLinearNs2852 ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → IsWittSubspacePropPred16 F ι Λ →
      ∃ c : MatrixMatrixDetStruct P.convexMeasureDef_26 Λ, c.η = polynomialRingsDef_614 P.patch ι

def IsPolynomialRingsEqPred804 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (ι : E → F.val_fld_2828) (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : MatrixLinearNs2852 ρ h T)
    (P' : MatrixLinearNs2852 ρ h' T') (φ : P.convexMeasureDef_26.MatrixLinearStruct12 P'.convexMeasureDef_26) (e : E),
      φ.matrix *ᵥ (fun i => φ.mvpolyPolySuppDef_80 (P.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e i))) =
        fun i => P'.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P'.patch ι e i)

def IsPolynomialRingsEqPred1196 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (ι : E → F.val_fld_2828) (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k) (h : R)
    (P : MatrixLinearNs2852 ρ h (FractionRing ρ.Red)) (Γ : P.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct),
    (letI := P.algebra; IsDegIffPred4 (𝒟 := P.schemesCurvesDef_320) Γ) → F.val_fld_4926 = 1 →
    ∀ (t : kˣ) (φ : P.convexMeasureDef_26.MatrixLinearNs2736 Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.mvpolyPolySuppDef_80 (P.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e i))) =
        fun i => (t : k) • P.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e i)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806
