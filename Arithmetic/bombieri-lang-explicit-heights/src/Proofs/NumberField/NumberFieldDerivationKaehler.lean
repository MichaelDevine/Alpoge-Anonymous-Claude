module
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyDefs

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial Module aux_sym_4157

def auxDef_8873 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVarietyInternal k) (n : ℕ), 0 < n →
    IsGeneralTypeInternal k V.auxDef_212 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.mvpolyAevalDef_4 F

def numberFieldDef_83 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVarietyInternal k) (n : ℕ), 0 < n →
    ∀ Y : AuxNs400 k V.auxDef_212, Y.auxDef_4693 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.mvpolyAevalDef_4 F

def algHomDef_167 (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  HasTrdeg2 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriFormInternal k K n m), IndependentRatios2 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      auxDef_11757 k n m (O : Set K) (ω i)

def numberFieldDef_14 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVarietyInternal k) (n : ℕ), 0 < n →
    algHomDef_167 k V.auxDef_212 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.mvpolyAevalDef_4 F

def algHomSubalgebraDef_4 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), HasTrdeg2 k K n →
    Nonempty (AuxNs400 k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, kaehlerLocalizationSubalgebraDef n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def numberFieldDef_217 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg2 k K n → HasTrdeg2 ℚ K n

def derivationDef_58 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), HasTrdeg2 ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def numberFieldDerivationMatrixDef_2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : PluriFormInternal k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => wedgeD_2 k n (z e)) =
          ∏ e, (Matrix.of fun i j => aux_sym_1508 j (z e i)).det

def matrixDetSumDef_7 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.AuxNs2595 b q (c a)) ∧
      (∀ a e i, P.AuxNs2595 b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.aux_sym_1508 j (z a e i)).det) →
    P.prodDef_20 m 0 f

def numberFieldAlgHomSubalgebraDef_5 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : AuxNs400 k K), 0 < n → Y.auxDef_4693 n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def auxDef_3084 : Prop :=
  auxDef_8874 → numberFieldDef_217 → derivationDef_58 → numberFieldDerivationMatrixDef_2 → matrixDetSumDef_7 →
    numberFieldAlgHomSubalgebraDef_5

def numberFieldAlgHomSubalgebraDef_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVarietyInternal k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.auxDef_212), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.mvpolyAevalDef_4 F

def auxDef_7471 : Prop :=
  ∀ (k : Type) [Field k] (V : ProjVarietyInternal k), Nonempty (AuxNs400 k V.auxDef_212)

def algHomSubalgebraDef_9 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (AuxNs400 k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : AuxNs400 k K, ∀ b (q : PrimeSpectrum (Y.aux_sym_7565 b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), subalgebraDef_22 (A j) p ⊆ Y.aux_sym_5398 b q

def algHomDef_266 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → PluriFormInternal k K n m),
    Nonempty (AuxNs400 k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        auxDef_11757 k n m (O : Set K) (ω i)) →
      ∃ Y : AuxNs400 k K, ∀ i b (q : PrimeSpectrum (Y.aux_sym_7565 b)),
        auxDef_11757 k n m (Y.aux_sym_5398 b q) (ω i)

def localizationDef_6 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def subalgebraDef_23 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    kaehlerLocalizationSubalgebraDef n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ subalgebraDef_22 A p) → y ∈ subalgebraDef_22 A q

def auxDef_5759 : Prop := localizationDef_6 → subalgebraDef_23

def subalgebraDef_36 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    kaehlerLocalizationSubalgebraDef n A → HasTrdeg2 k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, mvpolyAlgHomAevalDef_18 k n O ∧ (O : Set K) = subalgebraDef_22 A p

def kaehlerSubalgebraSumDef : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ subalgebraDef_22 A q) →
      (∀ z ∈ subalgebraDef_22 A q, ∃ c : Fin n → K, (∀ i, c i ∈ subalgebraDef_22 A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : PluriFormInternal k K n m,
        auxDef_11757 k n m (subalgebraDef_22 A p) ω → ∃ h ∈ subalgebraDef_22 A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD_2 k n y : PluriFormInternal k K n m)

def auxDef_9994 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : PluriFormInternal k K n m),
    auxDef_11757 k n m Set.univ ω

def subalgebraDef_18 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    kaehlerLocalizationSubalgebraDef n A → HasTrdeg2 k K n → ∀ ω : PluriFormInternal k K n m,
      (∀ O : ValuationSubring K, mvpolyAlgHomAevalDef_18 k n O → auxDef_11757 k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, auxDef_11757 k n m (subalgebraDef_22 A q) ω

def auxDef_1895 : Prop :=
  subalgebraDef_23 → subalgebraDef_36 → kaehlerSubalgebraSumDef → auxDef_9994 →
    subalgebraDef_18

def auxDef_1583 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K),
    Y.auxDef_4693 n → IsGeneralTypeInternal k K n

def auxDef_13801 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : AuxNs400 ℚ K), Y.auxDef_4693 1

def auxDef_8228 : Prop :=
  ∀ V : ProjVarietyInternal ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.mvpolyAevalDef_4 ℚ

end aux_sym_5167.V.aux_sym_956
