module
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def coreArithmeticDef_1666 (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (kl val_fld_1420 : ℕ) : CoreArithmeticNs2422 where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + val_fld_1420
  val_fld_5168 := mul_pos hh (Real.exp_pos _)
  val_fld_6058 := hη
  prop_fld_1322 := val_fld_128

def zmodDef_112 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod N) :=
  ConvexMeasureNs1988.smul ((5 * m : ℝ≥0)⁻¹)
    (push (tensorLiouvilleDef_10 (Equiv.prodComm (MatrixLinearNs1586 κ m → ZMod N) ↥𝓔) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
      (convex_measure_prop_lem_130 (5 * m : ℝ≥0) Prod.fst (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R))))

def zmodDef_144 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod qs) :=
  core_arithmetic_prop_of_inj_lem 1 (fun _ => qs) (zmodDef_112 (w := w) 𝓔 N ϖ R)

def zmodDef_402 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod qs) :=
  ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ => q') (zmodDef_144 (w := w) 𝓔 N ϖ R qs))

end ArtinDedekindLSeries.Base
