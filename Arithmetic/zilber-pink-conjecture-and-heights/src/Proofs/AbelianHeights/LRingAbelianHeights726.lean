import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.WittSubspace.GMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def abelianHeightsDef_726 (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def artinGaloisDef_1580 (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section h_step_hyp_34454

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 core_arithmetic_le_lem_1694 : L) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O)

def mvpolyPolyIdealDef_180 : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨core_arithmetic_le_lem_1694, hy⟩]

def mvpolyPolyIdealDef_116 : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy))

instance mvpolyPolyIdealDef_116.prime_prop_of_irred_lem : (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).IsPrime := RingHom.ker_isPrime _

def IsSubmoduleIffPred42 : Type := Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)

instance IsSubmoduleIffPred42.primeDef_6 : CommRing (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))

instance IsSubmoduleIffPred42.val_fld_1364 : Algebra (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))

instance IsSubmoduleIffPred42.val_fld_876 : Algebra O (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))

instance IsSubmoduleIffPred42.schemes_curves_prop_lem_18 : IsLocalization (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
  inferInstanceAs (IsLocalization (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl
    (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))

def abelianHeightsDef_700 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* O :=
  IsLocalization.lift (M := (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl) (g := mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def mvpolyPolyDef_28 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy := algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (MvPolynomial.X 0)

def mvpolyPolyDef_1426 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy := algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (MvPolynomial.X 1)

def abelianHeightsDef_64 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy :=
  mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy ^ 2 * Ring.inverse (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1))

def derivAbsDef_2 (u : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy := (derivative (artinGaloisDef_1580 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).eval u

noncomputable def absDef_172 : ℕ → IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy × IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy
  | 0 => (0, 0)
  | 1 => (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy, mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
  | 2 =>
    let ℓ := derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
    ((abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) ℓ,
      (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addY (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) ℓ)
  | n + 3 =>
    let q := absDef_172 (n + 2)
    let ℓ := (q.2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (q.1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
    ((abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX q.1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) ℓ,
      (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addY q.1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) q.2 ℓ)

def abelianHeightsDef_168 (N : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy := (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (N - 1)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy

def abelianHeightsDef_374 (N : ℕ) : Fin 5 → IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy :=
  let l := abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy
  let x := fun i => (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1
  let a2 := -(1 + l)
  let matrixLinearDef_1608 := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (artinGaloisDef_1580 l).eval (x i) + x i * derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (x i))
  let n : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy := N
  let p := (a2 * Ring.inverse 3 - matrixLinearDef_1608) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end h_step_hyp_34454

def IsValEqPred4 {L : Type} [Field L] (O : ValuationSubring L) (convexMeasureDef_642 : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation convexMeasureDef_642 = 1 ∧
    O.valuation (1 - convexMeasureDef_642) = 1

def IsAbelianHeightsPropPred20 {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev abelianHeightsDef_72 {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def ValStruct48 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 : L)
    (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N → IsValEqPred4 O convexMeasureDef_642 N →
      ∃ (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) ∧
        IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) ∧
        ((abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) : O) : L) = convexMeasureDef_642 ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))
              (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)))
            (hi : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1)
              (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def AbelianHeightsStruct212 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 : L)
    (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N → IsValEqPred4 O convexMeasureDef_642 N →
      ∀ (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O),
        ∃ d : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), IsAbelianHeightsPropPred20 (O := O) d ∧
          d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy ∧
          d (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) ∧
          d (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 = 2 * (i : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).2 ∧
            d (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).2 = (i : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) * derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1) ∧
          abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0 ∧
          ((abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)) : O) : L) = -2 * (N : L) * core_arithmetic_le_lem_1694 ∧
          IsUnit (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)))

open Classical in
def AbelianHeightsStruct : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 : L)
    (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N → IsValEqPred4 O convexMeasureDef_642 N →
      ∀ (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O),
        (∃ complex_analytic_eq_lem_248 : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), IsAbelianHeightsPropPred20 (O := O) complex_analytic_eq_lem_248 ∧
          complex_analytic_eq_lem_248 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 1 ∧ complex_analytic_eq_lem_248 (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0) ∧
        ∀ complex_analytic_eq_lem_248 : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), IsAbelianHeightsPropPred20 (O := O) complex_analytic_eq_lem_248 →
          complex_analytic_eq_lem_248 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 1 → complex_analytic_eq_lem_248 (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0 →
            let Φ := AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 ((algebraMap O L).comp (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy))
            Φ (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0 ∧
            Φ (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = PowerSeries.C convexMeasureDef_642 + PowerSeries.X ∧
            ∃ hT : (CoreArithmeticNs2748 (abelianHeightsDef_72 (Φ (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)))).toAffine.Nonsingular
                (abelianHeightsDef_72 (Φ (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))) (abelianHeightsDef_72 (Φ (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, abelianHeightsDef_72 (Φ (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i)) =
                derivCoeffSumDef (abelianHeightsDef_72 (Φ (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def ArtinGaloisNs94 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 l' h_step_hyp_55438 h_step_hyp_30708 : F) (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694)
    (h' : (CoreArithmeticNs2748 l').toAffine.Nonsingular h_step_hyp_55438 h_step_hyp_30708),
    5 ≤ N → addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N → addOrderOf (Point.some h_step_hyp_55438 h_step_hyp_30708 h') = N →
    Core.primeSpectrumPrimeSpectrumDef_4 w (2 * (N : F)) = 1 → Core.primeSpectrumPrimeSpectrumDef_4 w 3 = 1 → Core.primeSpectrumPrimeSpectrumDef_4 w (k.factorial : F) = 1 →
    Core.primeSpectrumPrimeSpectrumDef_4 w convexMeasureDef_642 = 1 → Core.primeSpectrumPrimeSpectrumDef_4 w (1 - convexMeasureDef_642) = 1 → Core.primeSpectrumPrimeSpectrumDef_4 w l' = 1 → Core.primeSpectrumPrimeSpectrumDef_4 w (1 - l') = 1 →
    Core.primeSpectrumPrimeSpectrumDef_4 w (h_step_hyp_55438 - x1) < 1 → Core.primeSpectrumPrimeSpectrumDef_4 w (h_step_hyp_30708 - core_arithmetic_le_lem_1694) < 1 → l' ≠ convexMeasureDef_642 →
      Core.WittSubspaceNs48 w (derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)))
        (derivCoeffSumDef l' (AddSubgroup.zmultiples (Point.some h_step_hyp_55438 h_step_hyp_30708 h'))) k

def ArtinGaloisNs1838 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 : F)
    (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694),
    convexMeasureDef_642 ≠ 0 → convexMeasureDef_642 ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N →
      Core.MatrixLinearNs1300 (derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h))) M → N ≤ 16 * M ^ 9

end

end AbelianHeightsNs446.L
