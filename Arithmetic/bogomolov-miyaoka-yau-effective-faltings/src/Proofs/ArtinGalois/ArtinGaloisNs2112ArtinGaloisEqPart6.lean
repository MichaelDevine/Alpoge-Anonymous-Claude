import Proofs.SchemesCurves.SchemeSettingBombieriLang

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting NumberField Module Height
open scoped ENNReal

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def IsArtinGaloisEqPred2 (X : ArtinGaloisNs80 L K) : Prop := ∀ b, Algebra.Smooth L (X.artin_galois_eq_lem_7100 b)

def PolynomialRingsTransportNs2 (X : ArtinGaloisNs80 L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.localRing b q

def ArtinGaloisNs2620 (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def ArtinGaloisNs2368 (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), ArtinGaloisNs2620 O π ∧ ArtinGaloisNs2620 D u ∧ O.valuation (u : K) = O.valuation π ^ e

def artinGaloisDef_496 (X : ArtinGaloisNs80 L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : PolynomialRingsTransportNs2 X O ∧ ArtinGaloisNs2368 E O D e), e * μ O

def IsArtinGaloisExistsPred28 (Y : ArtinGaloisNs80 L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : PluriForm L K p m) : Prop :=
  ∀ D, PolynomialRingsTransportNs2 Y D →
    ∃ (u : K) (a : ℕ), ArtinGaloisNs2620 D u ∧ a + m / μ D ≤ m ∧ IsRegularOn L p m (D : Set K) (u ^ a • ω)

def MatrixLinearNs2662 (Y : ArtinGaloisNs80 L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → PluriForm L K p m), IndependentRatios L p m ω ∧ ∀ i, IsArtinGaloisExistsPred28 Y μ (ω i)

def IsArtinGaloisExistsPred66 {E : IntermediateField L K} (X : ArtinGaloisNs80 L K) (Y : ArtinGaloisNs80 L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.localRing b q

def IsArtinGaloisMemPred60 (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def IsArtinGaloisExistsPred324 (E : IntermediateField L K) : Prop := Nonempty (ArtinGaloisNs80 L E) ∧ ∃ p, 0 < p ∧ HasTrdeg L E p ∧
  ∀ (X : ArtinGaloisNs80 L K) (Y : ArtinGaloisNs80 L E), IsArtinGaloisEqPred2 X → IsArtinGaloisEqPred2 Y → IsArtinGaloisExistsPred66 X Y → MatrixLinearNs2662 Y (artinGaloisDef_496 X 1 E) p

variable (L K) in
def IsArtinGaloisEqPred708 : Prop := ∀ E : IntermediateField L K, IsArtinGaloisMemPred60 E → ¬ IsArtinGaloisExistsPred324 E

def submodule_abs_le_of_matrix_lem (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def polynomial_rings_eq_lem_76 (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) : Set K :=
  {w | ∃ s a : X.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure PolynomialRingsNs1372 (X : ArtinGaloisNs80 L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  witt_subspace_le_lem_176 : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def power_2 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriForm L K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD L p τ : PluriForm L K p m)

def IsArtinGaloisPropPred76 (X : ArtinGaloisNs80 L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : ArtinGaloisNs80 L K} (Δ : PolynomialRingsNs1372 X)

def mvpolyPolyDef_636 (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure PolynomialRingsNs1616 (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : submodule_abs_le_of_matrix_lem (X.localRing b q) z = polynomial_rings_eq_lem_76 X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, submodule_abs_le_of_matrix_lem (X.localRing b q) (mvpolyPolyDef_636 Δ b j) = submodule_abs_le_of_matrix_lem (X.localRing b q) ![(ι j).elim 1 z]

def IsIdealPrimeExistsPred22 (n : ℕ) : Prop := HasTrdeg L K n ∧ IsArtinGaloisEqPred2 X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), PolynomialRingsNs1616 Δ b q z ι

def IsValExistsPred4 (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (mvpolyPolyDef_636 Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def IsArtinGaloisExistsPred246 (E : IntermediateField L K) : Prop := Nonempty (ArtinGaloisNs80 L E) ∧ ∃ p, 0 < p ∧ HasTrdeg L E p ∧
  ∀ Y : ArtinGaloisNs80 L E, IsArtinGaloisEqPred2 Y → MatrixLinearNs2662 Y (artinGaloisDef_496 X (IsValExistsPred4 Δ) E) p

def IsArtinGaloisEqPred322 : Prop := ∀ E : IntermediateField L K, IsArtinGaloisMemPred60 E → ¬ IsArtinGaloisExistsPred246 Δ E

def IsArtinGaloisPropPred32 (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : PluriForm L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => wedgeD L p (z ∘ J e) : PluriForm L K p m)

def IsFinPlaceIdealPrimeExistsPred (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios L p m (fun i => power_2 L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), PolynomialRingsNs1616 Δ b q z ι ∧ IsArtinGaloisPropPred32 Δ (X.localRing b q) z ι (power_2 L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def IsIdealNormIdealFinPlaceExistsPred2 [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  IsArtinGaloisPropPred76 X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def ArtinGaloisNs2166 (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  IsArtinGaloisPropPred76 X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def IsMvpolyPolyMvpolyExistsPred {E : IntermediateField L K} (Y : ArtinGaloisNs80 L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def PolynomialRingsTransportNs {E : IntermediateField L K} (Y : ArtinGaloisNs80 L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, IsMvpolyPolyMvpolyExistsPred X Y y Q.rep}.Finite

def IsAbsMvpolyPolyExistsPred4 {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def ArtinGaloisStruct304 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | IsArtinGaloisPropPred76 X (algebraMap F L ∘ y)} → IsArtinGaloisEqPred708 L K

def MvpolyPolyAbsStruct26 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (E : IntermediateField L K) (Y : ArtinGaloisNs80 L E), IsArtinGaloisEqPred2 X → IsArtinGaloisExistsPred324 E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      PolynomialRingsTransportNs X Y G {y : Fin (X.M + 1) → F | IsArtinGaloisPropPred76 X (algebraMap F L ∘ y)}

def FinPlaceAbsStruct2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (n : ℕ), IsIdealPrimeExistsPred22 Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | IsIdealNormIdealFinPlaceExistsPred2 Δ S y} → IsArtinGaloisEqPred322 Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | ArtinGaloisNs2166 Δ T y} → IsArtinGaloisEqPred322 Δ

def MvpolyPolyFinPlaceStruct4 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (n : ℕ) (E : IntermediateField L K) (Y : ArtinGaloisNs80 L E), IsIdealPrimeExistsPred22 Δ n → IsArtinGaloisExistsPred246 Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      PolynomialRingsTransportNs X Y G {y | IsIdealNormIdealFinPlaceExistsPred2 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      PolynomialRingsTransportNs X Y G {y | ArtinGaloisNs2166 Δ T y}

def MvpolyPolyFinPlaceStruct2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (n : ℕ), 0 < n → IsIdealPrimeExistsPred22 Δ n → MatrixLinearNs2662 X (IsValExistsPred4 Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      IsAbsMvpolyPolyExistsPred4 G {y | IsIdealNormIdealFinPlaceExistsPred2 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      IsAbsMvpolyPolyExistsPred4 G {y | ArtinGaloisNs2166 Δ T y}

def InfPlaceIdealNormIdealStruct14 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X) (n : ℕ) (E : IntermediateField L K) (Y : ArtinGaloisNs80 L E), IsIdealPrimeExistsPred22 Δ n →
  IsArtinGaloisExistsPred246 Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        IsIdealNormIdealFinPlaceExistsPred2 Δ S y → IsMvpolyPolyMvpolyExistsPred X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def ArtinGaloisStruct546 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (n : ℕ), IsIdealPrimeExistsPred22 Δ n →
  (IsArtinGaloisEqPred322 Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), IsFinPlaceIdealPrimeExistsPred Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (ArtinGaloisNs80 L E) → HasTrdeg L E p → (IsArtinGaloisExistsPred246 Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), IsFinPlaceIdealPrimeExistsPred Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def ArtinGaloisStruct636 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (ArtinGaloisNs80 L K) → (IsArtinGaloisEqPred708 L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios L p m (fun i => power_2 L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn L p m (O : Set K) (power_2 L m τ (f i))) ∧
    (IsArtinGaloisEqPred708 L K ↔ ∀ E : IntermediateField L K, ¬ IsArtinGaloisExistsPred324 E)

end Arithmetic2.ArtinGaloisNs2112
