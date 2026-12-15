import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.AbelianHeights.VAbs186
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.ArtinGalois.FFramesFrame
import Proofs.AbelianHeights.GLogHeightFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem abelian_heights_eq_lem_1154 {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) : G.abelianHeightsDef_340 (derivCoeffSumDef l C) = V.abelianHeightsDef_836 l C := by
  funext i
  fin_cases i <;> rfl

def FinrankStruct26 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (CoreArithmeticNs2718 W) ≤ 6 * Module.finrank ℚ K

def PolyCoeffSumStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ CoreArithmeticNs2718 W) → (∑ᶠ S ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n), g.eval (wittSubspaceDef_1026 S)) ∈ CoreArithmeticNs2718 W

def PrimeSpectrumGaloisIdealStruct : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (artinGaloisDef_174 lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.primeSpectrumPrimeSpectrumDef_4 v (ι lam) ≠ 1 ∨ Core.primeSpectrumPrimeSpectrumDef_4 v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          TensorLiouvilleNs68 w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.primeSpectrumPrimeSpectrumDef_4 w a ≤ 1 → Core.primeSpectrumPrimeSpectrumDef_4 w (s a - a) < 1)

def IsAbelianHeightsExistsPred48 : Prop :=
  ∀ (towerBound h_step_hyp_47390 : Type) [Field towerBound] [Field h_step_hyp_47390] [CharZero towerBound] [CharZero h_step_hyp_47390] [DecidableEq towerBound]
    [DecidableEq h_step_hyp_47390] (φ : towerBound →+* h_step_hyp_47390) (l : towerBound)
    (m : (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 (φ l)).toAffine.Point),
    (∀ (x y : towerBound) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y),
        ∃ h' : (CoreArithmeticNs2748 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      nat_deg_exists_lem (φ l) (C.map m) = nat_deg_exists_lem l C ∧ (∀ i, derivCoeffSumDef (φ l) (C.map m) i = φ (derivCoeffSumDef l C i)) ∧
        CoreArithmeticNs3878 (φ l) (C.map m) = (CoreArithmeticNs3878 l C).map φ ∧ V.artinGaloisDef_1432 (φ l) (C.map m) = φ (V.artinGaloisDef_1432 l C)

def IsAbelianHeightsExistsPred170 : Prop :=
  ∀ (towerBound h_step_hyp_47390 : Type) [Field towerBound] [Field h_step_hyp_47390] [CharZero towerBound] [CharZero h_step_hyp_47390] [DecidableEq towerBound]
    [DecidableEq h_step_hyp_47390] (φ : towerBound →+* h_step_hyp_47390) (l : towerBound)
    (m : (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 (φ l)).toAffine.Point),
    (∀ (x y : towerBound) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y),
        ∃ h' : (CoreArithmeticNs2748 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      (nat_deg_exists_lem (φ l) (C.map m) = nat_deg_exists_lem l C ∧ (∀ i, derivCoeffSumDef (φ l) (C.map m) i = φ (derivCoeffSumDef l C i)) ∧
        CoreArithmeticNs3878 (φ l) (C.map m) = (CoreArithmeticNs3878 l C).map φ ∧ V.artinGaloisDef_1432 (φ l) (C.map m) = φ (V.artinGaloisDef_1432 l C)) ∧
      matrixLinearDef_1608 (φ l) (C.map m) = φ (matrixLinearDef_1608 l C) ∧ lin_indep_iff_of_mvpoly_poly_lem (φ l) (C.map m) = φ (lin_indep_iff_of_mvpoly_poly_lem l C) ∧
        matrix_linear_iff_of_mvpoly_poly_lem_2 (φ l) (C.map m) = φ (matrix_linear_iff_of_mvpoly_poly_lem_2 l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def GaloisStruct24 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → ∀ fr : Frame W,
      NumberField (SchemesCurvesNs922 fr T) ∧ IsGalois ℚ (SchemesCurvesNs922 fr T) ∧ (∀ x ∈ CoreArithmeticNs2718 W, x ∈ SchemesCurvesNs922 fr T) ∧
      ∀ fr' ∈ ({fr, fr.artinGaloisDef_204, fr.artinGaloisDef_514} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ SchemesCurvesNs922 fr T) (core_arithmetic_le_lem_1384 : (CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : SchemesCurvesNs922 fr T)).toAffine.Point),
          addOrderOf core_arithmetic_le_lem_1384 = N ∧ ((wittSubspaceDef_1026 core_arithmetic_le_lem_1384 : SchemesCurvesNs922 fr T) : AlgebraicClosure K) = wittSubspaceDef_1026 (fr'.IsConvexMeasureExistsPred2 T) ∧
            ((absDef_186 core_arithmetic_le_lem_1384 : SchemesCurvesNs922 fr T) : AlgebraicClosure K) = absDef_186 (fr'.IsConvexMeasureExistsPred2 T)

def IsTendstoEqPred14 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.artinGaloisDef_204, fr.artinGaloisDef_514} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (CoreArithmeticNs2718 W)), Core.primeSpectrumPrimeSpectrumDef_4 v (2 * (N : CoreArithmeticNs2718 W)) = 1 →
        Core.primeSpectrumPrimeSpectrumDef_4 v fr'.artinGaloisDef_810 < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α) ≠ 0 ∧ ∃ hγ : V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α) ∈ CoreArithmeticNs2718 W,
          Core.primeSpectrumPrimeSpectrumDef_4 v (⟨V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α), hγ⟩ : CoreArithmeticNs2718 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            affineHeight (V.artinGaloisDef_1432 fr'.lam (fr'.ArtinGaloisNs2926 N T α)) ≤ 2 * affineHeight fr'.lam + 20 * Real.log (2 * N)

def IsTendstoEqPred10 : Prop :=
  IsTendstoEqPred14 → G.FinPlaceLogHeightLogStruct2 → G.MatrixLinearNs2260 → G.PrimeSpectrumIdealNormIdealStruct18 → G.PrimeSpectrumIdealNormIdealStruct10 → G.PrimeSpectrumFinPlaceInjStruct → G.PrimeSpectrumIdealNormIdealStruct2 → G.LogStruct4 → LogStruct10

def DiscrPrimeStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
    MatrixLinearNs708 W N T → 5 ≤ N → ∀ (fr : Frame W) (absSumDef_12 : ℕ), 1024 ≤ absSumDef_12 →
      affineHeight fr.lam ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.abelianHeightsDef_240 absSumDef_12 < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (artinGaloisDef_174 fr.artinGaloisDef_810) ∧
            ∀ v : HeightOneSpectrum (𝓞 (CoreArithmeticNs2718 W)), (p : 𝓞 (CoreArithmeticNs2718 W)) ∈ v.asIdeal →
              v.valuation (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 = 1 ∧ v.valuation (CoreArithmeticNs2718 W) (1 - fr.artinGaloisDef_810) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ))

def IsAbelianHeightsEqPred74 : Prop := DiscrPrimeStruct2 → MatrixLinearNs1124 → GaloisStruct24 → G.PrimeSpectrumIdealNormIdealStruct18 → G.PrimeSpectrumIdealNormIdealStruct2 → FinrankLogStruct4

def IsFinrankLogLePred : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
      MatrixLinearNs708 W N T → MatrixLinearNs650 A B (Module.finrank ℚ K) ^ linear_recurrence_eq_lem_486 < N → ∀ fr : Frame W,
        fr.H ≤ (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) * (Core.abelianHeightsDef_240 (MatrixLinearNs650 A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def IsAbelianHeightsEqPred390 : Prop := FinrankStruct26 → G.FinrankStruct92 → G.PrimeSpectrumIdealNormIdealStruct18 → LogStruct10 → FinrankLogStruct4 → IsFinrankLogLePred

def IsFinrankCardExistsPred2 : Prop := G.LinearRecurrenceNs82 → IsFinrankLogLePred → IsFinrankLogLePred4

end

end AbelianHeightsNs446.F
