module
public import Proofs.PolynomialRings.SchemeSettingPolynomialRingsNs1224

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Module AbcStatement

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) (n : ℕ), 0 < n →
    IsGeneralType k V.SchemesCurvesStruct8 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.IsMvpolyPolyExistsPred16 F

def SchemesCurvesStruct96 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) (n : ℕ), 0 < n →
    ∀ Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8, Y.IsPrimeExistsPred74 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.IsMvpolyPolyExistsPred16 F

def IsSchemesCurvesExistsPred108 (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn k n m (O : Set K) (ω i)

def SchemesCurvesStruct14 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) (n : ℕ), 0 < n →
    IsSchemesCurvesExistsPred108 k V.SchemesCurvesStruct8 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.IsMvpolyPolyExistsPred16 F

def SchemesCurvesStruct88 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), HasTrdeg k K n →
    Nonempty (ArtinGaloisNs80 k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, IsIdealPrimeSumExistsPred n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def SchemesCurvesStruct278 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg k K n → HasTrdeg ℚ K n

def SchemesCurvesStruct112 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), HasTrdeg ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def MatrixDetInjStruct2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : PluriForm k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => wedgeD k n (z e)) =
          ∏ e, (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (z e i)).det

def IsMatrixDetSumExistsPred8 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.ArtinGaloisRegularNs b q (c a)) ∧
      (∀ a e i, P.ArtinGaloisRegularNs b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (z a e i)).det) →
    P.IsSumProdExistsPred2 m 0 f

def SchemesCurvesStruct282 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : ArtinGaloisNs80 k K), 0 < n → Y.IsPrimeExistsPred74 n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def IsSchemesCurvesEqPred84 : Prop :=
  IsSumLePred70 → SchemesCurvesStruct278 → SchemesCurvesStruct112 → MatrixDetInjStruct2 → IsMatrixDetSumExistsPred8 →
    SchemesCurvesStruct282

def SchemesCurvesStruct188 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.SchemesCurvesStruct8), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.IsMvpolyPolyExistsPred16 F

def SchemesCurvesStruct152 : Prop :=
  ∀ (k : Type) [Field k] (V : PolynomialRingsNs1224 k), Nonempty (ArtinGaloisNs80 k V.SchemesCurvesStruct8)

def PrimeStruct132 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (ArtinGaloisNs80 k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : ArtinGaloisNs80 k K, ∀ b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), IsIdealAbsPrimeExistsPred (A j) p ⊆ Y.localRing b q

def PrimeStruct158 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → PluriForm k K n m),
    Nonempty (ArtinGaloisNs80 k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        IsRegularOn k n m (O : Set K) (ω i)) →
      ∃ Y : ArtinGaloisNs80 k K, ∀ i b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)),
        IsRegularOn k n m (Y.localRing b q) (ω i)

def IdealPrimeStruct36 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def IdealPrimeStruct54 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    IsIdealPrimeSumExistsPred n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ IsIdealAbsPrimeExistsPred A p) → y ∈ IsIdealAbsPrimeExistsPred A q

def IsSchemesCurvesEqPred172 : Prop := IdealPrimeStruct36 → IdealPrimeStruct54

def IdealPrimeStruct72 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    IsIdealPrimeSumExistsPred n A → HasTrdeg k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, IsDivisorial k n O ∧ (O : Set K) = IsIdealAbsPrimeExistsPred A p

def PrimeSumStruct6 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ IsIdealAbsPrimeExistsPred A q) →
      (∀ z ∈ IsIdealAbsPrimeExistsPred A q, ∃ c : Fin n → K, (∀ i, c i ∈ IsIdealAbsPrimeExistsPred A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : PluriForm k K n m,
        IsRegularOn k n m (IsIdealAbsPrimeExistsPred A p) ω → ∃ h ∈ IsIdealAbsPrimeExistsPred A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD k n y : PluriForm k K n m)

def SchemesCurvesStruct214 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : PluriForm k K n m),
    IsRegularOn k n m Set.univ ω

def PrimeStruct98 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    IsIdealPrimeSumExistsPred n A → HasTrdeg k K n → ∀ ω : PluriForm k K n m,
      (∀ O : ValuationSubring K, IsDivisorial k n O → IsRegularOn k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, IsRegularOn k n m (IsIdealAbsPrimeExistsPred A q) ω

def IsSchemesCurvesEqPred50 : Prop :=
  IdealPrimeStruct54 → IdealPrimeStruct72 → PrimeSumStruct6 → SchemesCurvesStruct214 →
    PrimeStruct98

def SchemesCurvesStruct30 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : ArtinGaloisNs80 k K),
    Y.IsPrimeExistsPred74 n → IsGeneralType k K n

def SchemesCurvesStruct288 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : ArtinGaloisNs80 ℚ K), Y.IsPrimeExistsPred74 1

def IsSchemesCurvesEqPred242 : Prop :=
  ∀ V : PolynomialRingsNs1224 ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.IsMvpolyPolyExistsPred16 ℚ

end Arithmetic2.V.SchemeSetting
