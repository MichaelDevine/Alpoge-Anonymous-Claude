import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def weierstrassDef_65 (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def aux_sym_10732 (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section h_step_30373

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 aux_sym_2778 : L) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O)

def aux_sym_8985 : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨aux_sym_2778, hy⟩]

def aux_sym_5665 : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (aux_sym_8985 O x1 aux_sym_2778 hx hy))

instance aux_sym_5665.of_poly_aeval_lem_2 : (aux_sym_5665 O x1 aux_sym_2778 hx hy).IsPrime := RingHom.ker_isPrime _

def aux_sym_7019 : Type := Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)

instance aux_sym_7019.primeDef : CommRing (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))

instance aux_sym_7019.h_step_10883 : Algebra (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))

instance aux_sym_7019.h_step_7189 : Algebra O (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))

instance aux_sym_7019.of_subalgebra_lem_3 : IsLocalization (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
  inferInstanceAs (IsLocalization (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl
    (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))

def aux_sym_9029 : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* O :=
  IsLocalization.lift (M := (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl) (g := aux_sym_8985 O x1 aux_sym_2778 hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def mvpolyAlgHomDef : aux_sym_7019 O x1 aux_sym_2778 hx hy := algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) (MvPolynomial.X 0)

def aux_sym_10926 : aux_sym_7019 O x1 aux_sym_2778 hx hy := algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) (MvPolynomial.X 1)

def aux_sym_966 : aux_sym_7019 O x1 aux_sym_2778 hx hy :=
  mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - aux_sym_10926 O x1 aux_sym_2778 hx hy ^ 2 * Ring.inverse (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1))

def evalDef_4 (u : aux_sym_7019 O x1 aux_sym_2778 hx hy) : aux_sym_7019 O x1 aux_sym_2778 hx hy := (derivative (aux_sym_10732 (aux_sym_966 O x1 aux_sym_2778 hx hy))).eval u

noncomputable def auxDef_4087 : ℕ → aux_sym_7019 O x1 aux_sym_2778 hx hy × aux_sym_7019 O x1 aux_sym_2778 hx hy
  | 0 => (0, 0)
  | 1 => (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy, aux_sym_10926 O x1 aux_sym_2778 hx hy)
  | 2 =>
    let ℓ := evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) * Ring.inverse (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)
    ((weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) ℓ,
      (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addY (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
        (aux_sym_10926 O x1 aux_sym_2778 hx hy) ℓ)
  | n + 3 =>
    let q := auxDef_4087 (n + 2)
    let ℓ := (q.2 - aux_sym_10926 O x1 aux_sym_2778 hx hy) * Ring.inverse (q.1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)
    ((weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addX q.1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) ℓ,
      (weierstrassDef_65 (aux_sym_966 O x1 aux_sym_2778 hx hy)).toAffine.addY q.1 (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) q.2 ℓ)

def aux_sym_1977 (N : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy := (auxDef_4087 O x1 aux_sym_2778 hx hy (N - 1)).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy

def finsetEvalSumDef (N : ℕ) : Fin 5 → aux_sym_7019 O x1 aux_sym_2778 hx hy :=
  let l := aux_sym_966 O x1 aux_sym_2778 hx hy
  let x := fun i => (auxDef_4087 O x1 aux_sym_2778 hx hy i).1
  let a2 := -(1 + l)
  let aux_sym_10903 := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, evalDef_4 O x1 aux_sym_2778 hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (aux_sym_10732 l).eval (x i) + x i * evalDef_4 O x1 aux_sym_2778 hx hy (x i))
  let n : aux_sym_7019 O x1 aux_sym_2778 hx hy := N
  let p := (a2 * Ring.inverse 3 - aux_sym_10903) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end h_step_30373

def auxDef_10305 {L : Type} [Field L] (O : ValuationSubring L) (aux_sym_7933 : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation aux_sym_7933 = 1 ∧
    O.valuation (1 - aux_sym_7933) = 1

def derivationAlgHomDef_27 {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev aux_sym_1056 {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def ringHomDef_109 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (aux_sym_7933 x1 aux_sym_2778 : L)
    (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 aux_sym_2778 h) = N → auxDef_10305 O aux_sym_7933 N →
      ∃ (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((auxDef_4087 O x1 aux_sym_2778 hx hy i).1 - mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) ∧
        IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)) ∧
        ((aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy) : O) : L) = aux_sym_7933 ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))
              (α (aux_sym_10926 O x1 aux_sym_2778 hx hy)))
            (hi : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (auxDef_4087 O x1 aux_sym_2778 hx hy i).1)
              (α (auxDef_4087 O x1 aux_sym_2778 hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def derivationDef_120 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (aux_sym_7933 x1 aux_sym_2778 : L)
    (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 aux_sym_2778 h) = N → auxDef_10305 O aux_sym_7933 N →
      ∀ (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O),
        ∃ d : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy), derivationAlgHomDef_27 (O := O) d ∧
          d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 2 * aux_sym_10926 O x1 aux_sym_2778 hx hy ∧
          d (aux_sym_10926 O x1 aux_sym_2778 hx hy) = evalDef_4 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) ∧
          d (aux_sym_966 O x1 aux_sym_2778 hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 = 2 * (i : aux_sym_7019 O x1 aux_sym_2778 hx hy) * (auxDef_4087 O x1 aux_sym_2778 hx hy i).2 ∧
            d (auxDef_4087 O x1 aux_sym_2778 hx hy i).2 = (i : aux_sym_7019 O x1 aux_sym_2778 hx hy) * evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1) ∧
          aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0 ∧
          ((aux_sym_9029 O x1 aux_sym_2778 hx hy (d (aux_sym_1977 O x1 aux_sym_2778 hx hy N)) : O) : L) = -2 * (N : L) * aux_sym_2778 ∧
          IsUnit (aux_sym_9029 O x1 aux_sym_2778 hx hy (d (aux_sym_1977 O x1 aux_sym_2778 hx hy N)))

open Classical in
def derivationMvpolyPowerSeriesDef : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (aux_sym_7933 x1 aux_sym_2778 : L)
    (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 aux_sym_2778 h) = N → auxDef_10305 O aux_sym_7933 N →
      ∀ (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O),
        (∃ aux_sym_2868 : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy), derivationAlgHomDef_27 (O := O) aux_sym_2868 ∧
          aux_sym_2868 (aux_sym_966 O x1 aux_sym_2778 hx hy) = 1 ∧ aux_sym_2868 (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0) ∧
        ∀ aux_sym_2868 : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy), derivationAlgHomDef_27 (O := O) aux_sym_2868 →
          aux_sym_2868 (aux_sym_966 O x1 aux_sym_2778 hx hy) = 1 → aux_sym_2868 (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0 →
            let Φ := aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 ((algebraMap O L).comp (aux_sym_9029 O x1 aux_sym_2778 hx hy))
            Φ (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0 ∧
            Φ (aux_sym_966 O x1 aux_sym_2778 hx hy) = PowerSeries.C aux_sym_7933 + PowerSeries.X ∧
            ∃ hT : (aux_sym_7379 (aux_sym_1056 (Φ (aux_sym_966 O x1 aux_sym_2778 hx hy)))).toAffine.Nonsingular
                (aux_sym_1056 (Φ (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))) (aux_sym_1056 (Φ (aux_sym_10926 O x1 aux_sym_2778 hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, aux_sym_1056 (Φ (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i)) =
                aux_sym_2737 (aux_sym_1056 (Φ (aux_sym_966 O x1 aux_sym_2778 hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def AuxNs459 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (aux_sym_7933 x1 aux_sym_2778 l' h_step_49086 h_step_27106 : F) (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778)
    (h' : (aux_sym_7379 l').toAffine.Nonsingular h_step_49086 h_step_27106),
    5 ≤ N → addOrderOf (Point.some x1 aux_sym_2778 h) = N → addOrderOf (Point.some h_step_49086 h_step_27106 h') = N →
    Core.numberFieldDef_19 w (2 * (N : F)) = 1 → Core.numberFieldDef_19 w 3 = 1 → Core.numberFieldDef_19 w (k.factorial : F) = 1 →
    Core.numberFieldDef_19 w aux_sym_7933 = 1 → Core.numberFieldDef_19 w (1 - aux_sym_7933) = 1 → Core.numberFieldDef_19 w l' = 1 → Core.numberFieldDef_19 w (1 - l') = 1 →
    Core.numberFieldDef_19 w (h_step_49086 - x1) < 1 → Core.numberFieldDef_19 w (h_step_27106 - aux_sym_2778) < 1 → l' ≠ aux_sym_7933 →
      Core.AuxNs272 w (aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)))
        (aux_sym_2737 l' (AddSubgroup.zmultiples (Point.some h_step_49086 h_step_27106 h'))) k

def aux_sym_6390 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (aux_sym_7933 x1 aux_sym_2778 : F)
    (h : (aux_sym_7379 aux_sym_7933).toAffine.Nonsingular x1 aux_sym_2778),
    aux_sym_7933 ≠ 0 → aux_sym_7933 ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 aux_sym_2778 h) = N →
      Core.AuxNs3273 (aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h))) M → N ≤ 16 * M ^ 9

end

end aux_sym_8266.L
