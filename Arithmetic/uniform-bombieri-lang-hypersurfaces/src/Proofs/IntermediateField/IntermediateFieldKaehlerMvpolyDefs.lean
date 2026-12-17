module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial

structure ProjVarietyInternal (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVarietyInternal.isPrime

namespace ProjVarietyInternal

variable {k : Type} [Field k] (V : ProjVarietyInternal k)

abbrev mvpolyLocalizationDef_2 : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def aux_sym_271 (i : Fin (V.M + 1)) : V.mvpolyLocalizationDef_2 :=
  algebraMap _ V.mvpolyLocalizationDef_2 (Ideal.Quotient.mk V.ideal (X i))

noncomputable def auxDef_212 : IntermediateField k V.mvpolyLocalizationDef_2 :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.aux_sym_271 i / V.aux_sym_271 j}

def aux_decl_954 {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def mvpolyAevalDef_4 (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.aux_decl_954 x → aeval x G = 0

instance [CharZero k] : CharZero V.auxDef_212 :=
  charZero_of_injective_algebraMap (algebraMap k V.auxDef_212).injective

end ProjVarietyInternal

structure AuxNs400 (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  intermediate_field_fld_3 : IntermediateField.adjoin k (Set.range x) = ⊤

namespace AuxNs400

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K)

def aux_sym_7565 (b : Fin (Y.M + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b)

def aux_sym_5398 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b)) : Set K :=
  {y | ∃ s : Y.aux_sym_7565 b, s ∉ q.asIdeal ∧ (s : K) * y ∈ Y.aux_sym_7565 b}

def localizationDef_5 : Prop :=
  ∀ b (q : PrimeSpectrum (Y.aux_sym_7565 b)), IsRegularLocalRing (Localization.AtPrime q.asIdeal)

def aux_decl_873 (n : ℕ) : Prop :=
  Y.localizationDef_5 ∧ ∀ b (q : PrimeSpectrum (Y.aux_sym_7565 b)), ∃ y : Fin n → K,
    (∀ i, y i ∈ Y.aux_sym_5398 b q) ∧ ∀ z ∈ Y.aux_sym_5398 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ Y.aux_sym_5398 b q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end AuxNs400

section AuxNs6103

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def subalgebraDef_22 (A : Subalgebra k K) (q : PrimeSpectrum A) : Set K :=
  {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A}

def kaehlerLocalizationSubalgebraDef (n : ℕ) (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
    (∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal)) ∧
      ∀ q : PrimeSpectrum A, ∃ y : Fin n → K, (∀ i, y i ∈ subalgebraDef_22 A q) ∧
        ∀ z ∈ subalgebraDef_22 A q, ∃ c : Fin n → K, (∀ i, c i ∈ subalgebraDef_22 A q) ∧
          KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end AuxNs6103

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD_2 (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriFormInternal (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def auxDef_11757 (n m : ℕ) (S : Set K) (ω : PluriFormInternal k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD_2 k n (z a e) : PluriFormInternal k K n m)

variable (K) in
def HasTrdeg2 (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def mvpolyAlgHomAevalDef_18 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios2 (n m : ℕ) (ω : Fin (n + 1) → PluriFormInternal k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralTypeInternal (n : ℕ) : Prop :=
  HasTrdeg2 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriFormInternal k K n m), IndependentRatios2 k n m ω ∧
    ∀ i (O : ValuationSubring K), mvpolyAlgHomAevalDef_18 k n O → auxDef_11757 k n m (O : Set K) (ω i)

variable {k} in
def AuxNs400.auxDef_4693 (Y : AuxNs400 k K) (n : ℕ) : Prop :=
  HasTrdeg2 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriFormInternal k K n m), IndependentRatios2 k n m ω ∧
    ∀ i b (q : PrimeSpectrum (Y.aux_sym_7565 b)), auxDef_11757 k n m (Y.aux_sym_5398 b q) (ω i)

end aux_sym_5167.V.aux_sym_956
