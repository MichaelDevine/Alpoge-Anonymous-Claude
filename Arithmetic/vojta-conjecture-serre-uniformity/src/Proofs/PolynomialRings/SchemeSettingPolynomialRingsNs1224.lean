module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial

structure PolynomialRingsNs1224 (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] PolynomialRingsNs1224.isPrime

namespace PolynomialRingsNs1224

variable {k : Type} [Field k] (V : PolynomialRingsNs1224 k)

abbrev MvpolyPolyStruct28 : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def artinGaloisDef_50 (i : Fin (V.M + 1)) : V.MvpolyPolyStruct28 :=
  algebraMap _ V.MvpolyPolyStruct28 (Ideal.Quotient.mk V.ideal (X i))

noncomputable def SchemesCurvesStruct8 : IntermediateField k V.MvpolyPolyStruct28 :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.artinGaloisDef_50 i / V.artinGaloisDef_50 j}

def IsWittSubspacePropPred52 {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def IsMvpolyPolyExistsPred16 (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsWittSubspacePropPred52 x → aeval x G = 0

instance [CharZero k] : CharZero V.SchemesCurvesStruct8 :=
  charZero_of_injective_algebraMap (algebraMap k V.SchemesCurvesStruct8).injective

end PolynomialRingsNs1224

structure ArtinGaloisNs80 (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤

namespace ArtinGaloisNs80

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)

def artin_galois_eq_lem_7100 (b : Fin (Y.M + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b)

def localRing (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)) : Set K :=
  {y | ∃ s : Y.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal ∧ (s : K) * y ∈ Y.artin_galois_eq_lem_7100 b}

def IsIdealPrimeEqPred : Prop :=
  ∀ b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), IsRegularLocalRing (Localization.AtPrime q.asIdeal)

def IsSmooth (n : ℕ) : Prop :=
  Y.IsIdealPrimeEqPred ∧ ∀ b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), ∃ y : Fin n → K,
    (∀ i, y i ∈ Y.localRing b q) ∧ ∀ z ∈ Y.localRing b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ Y.localRing b q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end ArtinGaloisNs80

section WittSubspaceNs1084

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsIdealAbsPrimeExistsPred (A : Subalgebra k K) (q : PrimeSpectrum A) : Set K :=
  {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A}

def IsIdealPrimeSumExistsPred (n : ℕ) (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
    (∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal)) ∧
      ∀ q : PrimeSpectrum A, ∃ y : Fin n → K, (∀ i, y i ∈ IsIdealAbsPrimeExistsPred A q) ∧
        ∀ z ∈ IsIdealAbsPrimeExistsPred A q, ∃ c : Fin n → K, (∀ i, c i ∈ IsIdealAbsPrimeExistsPred A q) ∧
          KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end WittSubspaceNs1084

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

variable {k} in
def ArtinGaloisNs80.IsPrimeExistsPred74 (Y : ArtinGaloisNs80 k K) (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), IsRegularOn k n m (Y.localRing b q) (ω i)

end Arithmetic2.V.SchemeSetting
