import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart6

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting IntermediateField
open scoped ENNReal

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def MatrixLinearNs220 (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def IsValExistsPred2 (O : ValuationSubring K) (π : K) : Prop :=
  ArtinGaloisNs2620 O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def IsPolynomialRingsEqPred4 (Y' Y : ArtinGaloisNs80 L K) : Prop := ∀ b', ∃ b, Y.artin_galois_eq_lem_7100 b ≤ Y'.artin_galois_eq_lem_7100 b'

def IsPolynomialRingsEqPred1080 (X : ArtinGaloisNs80 L K) {E : IntermediateField L K} (Y : ArtinGaloisNs80 L E) : Prop := ∀ O, PolynomialRingsTransportNs2 X O →
  O.comap (algebraMap E K) = ⊤ ∨ PolynomialRingsTransportNs2 Y (O.comap (algebraMap E K))

def TorusFourierNs6 {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def mvpolyPolyMvpolyDef {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def matrixDetDerivDef {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace PolynomialRingsNs1372
variable {X : ArtinGaloisNs80 L K} (Δ : PolynomialRingsNs1372 X)

variable (X) in
def empty : PolynomialRingsNs1372 X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def MvpolyPolyStruct58 (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def LinearRecurrenceNs {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (convexMeasureDef_462 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (convexMeasureDef_462 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.MvpolyPolyStruct58 O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.MvpolyPolyStruct58 O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (convexMeasureDef_462 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD L p (z a e) : PluriForm L K p m)

def IsFinPlaceEqZeroPred {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios L p m (fun i => power_2 L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.LinearRecurrenceNs O (power_2 L m τ (f i))

end PolynomialRingsNs1372

def PolynomialRingsStruct448 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IsFinPlaceEqZeroPred m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ matrixDetDerivDef D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / matrixDetDerivDef D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.MvpolyPolyStruct58 O j x ∧ y = x ^ Δ.weight j))

def WittSubspaceNs30 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : PluriForm L K p m), ∃ f, ω = power_2 L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : PluriForm L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => wedgeD L p (z e)) = ∏ e, mvpolyPolyMvpolyDef D (z e)

def PolynomialRingsStruct294 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : ArtinGaloisNs80 L K),
  ∃ Y' : ArtinGaloisNs80 L K, IsArtinGaloisEqPred2 Y' ∧ IsPolynomialRingsEqPred4 Y' Y

def PolynomialRingsNs1664 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ),
  HasTrdeg L K n → IsArtinGaloisEqPred2 X → ∀ b, IsIdealPrimeSumExistsPred n (X.artin_galois_eq_lem_7100 b)

def IsCoreArithmeticLePred478 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), HasTrdeg L K n → IsArtinGaloisEqPred2 X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, submodule_abs_le_of_matrix_lem (X.localRing b q) z = polynomial_rings_eq_lem_76 X b q

def Generate : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (z : Fin n → K), q.asIdeal.IsMaximal → submodule_abs_le_of_matrix_lem (X.localRing b q) z = polynomial_rings_eq_lem_76 X b q →
    ∀ w ∈ X.localRing b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def PolynomialRingsStruct386 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (ArtinGaloisNs80 L K) → ∃ n, HasTrdeg L K n

def CoreArithmeticNs2600 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal ∧ X.localRing b q ⊆ O

def ArtinGaloisCoreNs : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (O : ValuationSubring K),
  PolynomialRingsTransportNs2 X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, IsValExistsPred2 O π

def DivisorialModels : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ)
  (O : ValuationSubring K), HasTrdeg L K n → IsArtinGaloisEqPred2 X → PolynomialRingsTransportNs2 X O → IsDivisorial L n O

def ValStruct42 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (w : K), HasTrdeg L K n → IsArtinGaloisEqPred2 X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.localRing b p → w ∈ O) → w ∈ X.localRing b q

def ValAbsStruct : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (a : K), a ≠ 0 →
  {O | PolynomialRingsTransportNs2 X O ∧ O.valuation a ≠ 1}.Finite

def MatrixLinearStruct12 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), HasTrdeg L K n → HasTrdeg L E p → IsDivisorial L n O → O.comap (algebraMap E K) ≠ ⊤ →
    IsDivisorial L p (O.comap (algebraMap E K))

def CoreArithmeticNs154 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : ArtinGaloisNs80 L K) (T : Finset K),
  ∃ Y' : ArtinGaloisNs80 L K, IsPolynomialRingsEqPred4 Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.artin_galois_eq_lem_7100 b ∨ z⁻¹ ∈ Y'.artin_galois_eq_lem_7100 b

def WittSubspaceStruct6 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), HasTrdeg L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def IsCoreArithmeticExistsPred156 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : ArtinGaloisNs80 L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), HasTrdeg L K p → IsArtinGaloisEqPred2 Y → O ≠ ⊤ → (∀ a ∈ Y.artin_galois_eq_lem_7100 b, a ∈ O) →
  MatrixLinearNs220 L O z → (∀ i, ∃ g ∈ Y.artin_galois_eq_lem_7100 b, ∃ h ∈ Y.artin_galois_eq_lem_7100 b, O.valuation h = 1 ∧ z i = g / h) → PolynomialRingsTransportNs2 Y O

def ValStruct68 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (E : IntermediateField L K) (Y : ArtinGaloisNs80 L E) (n p : ℕ), HasTrdeg L K n → HasTrdeg L E p → IsArtinGaloisEqPred2 X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, PolynomialRingsTransportNs2 X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), MatrixLinearNs220 L O fun i => (Y.x (σ i) : K)

def PolynomialRingsStruct214 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (E : IntermediateField L K), IsArtinGaloisEqPred2 X → Nonempty (ArtinGaloisNs80 L E) → ∃ Y : ArtinGaloisNs80 L E, IsArtinGaloisEqPred2 Y ∧ IsPolynomialRingsEqPred1080 X Y

def SchemesCurvesNs798 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (z : Fin n → K), HasTrdeg L K n → q.asIdeal.IsMaximal →
  submodule_abs_le_of_matrix_lem (X.localRing b q) z = polynomial_rings_eq_lem_76 X b q → ∃ D : Fin n → Derivation L K K, TorusFourierNs6 D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRing b p, D i w ∈ X.localRing b p

def IsCoeffIffPred : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), TorusFourierNs6 D z → power_2 L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, mvpolyPolyMvpolyDef (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => wedgeD L p (z ∘ J e) : PluriForm L K p m)

def Chain2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, wedgeD L p y = j • wedgeD L p τ ∧
    ∀ D : Fin p → Derivation L K K, mvpolyPolyMvpolyDef D (fun i => (y i : K)) = j * mvpolyPolyMvpolyDef D fun i => (τ i : K)

def PolynomialRingsStruct54 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (IndependentRatios L p m (fun i => power_2 L m τ (f i)) ↔
    IndependentRatios L p m fun i => power_2 L m (fun a => (τ a : K)) (f i : K))

def SumProdStruct14 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → IsRegularOn L p m S (power_2 L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, mvpolyPolyMvpolyDef (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, mvpolyPolyMvpolyDef (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), HasTrdeg L E p →
  (∀ a : L, algebraMap L K a ∈ O) → ArtinGaloisNs2620 O π → ArtinGaloisNs2620 (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (mvpolyPolyMvpolyDef D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (mvpolyPolyMvpolyDef D fun i => (y i : K)) ≤ O.valuation (u : K))

def PrimeStruct26 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (n : ℕ) b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), PolynomialRingsNs1616 Δ b q z ι → TorusFourierNs6 D z → PolynomialRingsTransportNs2 X O → X.localRing b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → IsValExistsPred4 Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ ArtinGaloisNs2620 O (z i) ∧ IsValExistsPred4 Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def IdealPrimeStruct70 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : ArtinGaloisNs80 L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b))
  (z : Fin n → K) ι, IsIdealPrimeExistsPred22 Δ n → IsPolynomialRingsEqPred1080 X Y → IsTranscendenceBasis L τ →
  IsArtinGaloisExistsPred28 Y (artinGaloisDef_496 X (IsValExistsPred4 Δ) E) (power_2 L m τ g) → q.asIdeal.IsMaximal →
  PolynomialRingsNs1616 Δ b q z ι → IsArtinGaloisPropPred32 Δ (X.localRing b q) z ι (power_2 L m (fun a => (τ a : K)) (g : K))

def PrimeStruct16 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (z : Fin n → K) ι (ω : PluriForm L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → PolynomialRingsNs1616 Δ b q z ι → IsArtinGaloisPropPred32 Δ (X.localRing b q) z ι ω → X.localRing b q ⊆ O →
    Δ.LinearRecurrenceNs O ω

def IsMvpolyPolyEqPred96 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), IsValExistsPred2 O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    IsRegularOn L p m (O : Set K) (power_2 L m w (c / (∏ i, w i) ^ m))

def PolynomialRingsStruct256 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (p m : ℕ) (E : IntermediateField L K) (Y : ArtinGaloisNs80 L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  HasTrdeg L E p → Δ.IsFinPlaceEqZeroPred m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, IsArtinGaloisExistsPred28 Y (artinGaloisDef_496 X (IsValExistsPred4 Δ) E) (power_2 L m τ (f i))

def PolynomialRingsStruct246 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (ArtinGaloisNs80 L K) → Nonempty (ArtinGaloisNs80 L E)

def WittSubspaceStruct322 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IsFinPlaceEqZeroPred m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (ArtinGaloisNs80 L E) ∧ IsArtinGaloisMemPred60 E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def PolynomialRingsStruct428 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (E : IntermediateField L K), IsArtinGaloisExistsPred324 E → IsArtinGaloisExistsPred246 (PolynomialRingsNs1372.empty X) E

def PolynomialRingsStruct442 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), IsIdealPrimeExistsPred22 Δ n →
    (IsFinPlaceIdealPrimeExistsPred Δ n m τ f ↔ Δ.IsFinPlaceEqZeroPred m τ f)

def ValStruct70 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → IsArtinGaloisExistsPred324 (adjoin L {t})

end Arithmetic2.ArtinGaloisNs2112
