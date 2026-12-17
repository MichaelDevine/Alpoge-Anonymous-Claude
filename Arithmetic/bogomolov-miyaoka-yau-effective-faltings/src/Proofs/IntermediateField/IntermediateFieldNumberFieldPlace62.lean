import Proofs.NumberField.NumberFieldDerivationKaehler

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 NumberField Module Height
open scoped ENNReal

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def auxDef_92 (X : AuxNs400 L K) : Prop := ∀ b, Algebra.Smooth L (X.aux_sym_7565 b)

def AuxNs4105 (X : AuxNs400 L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.aux_sym_5398 b q

def AuxNs5700 (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def AuxNs5204 (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), AuxNs5700 O π ∧ AuxNs5700 D u ∧ O.valuation (u : K) = O.valuation π ^ e

def intermediateFieldEnnrealNnrealDef (X : AuxNs400 L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : AuxNs4105 X O ∧ AuxNs5204 E O D e), e * μ O

def ennrealNnrealDef (Y : AuxNs400 L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : PluriFormInternal L K p m) : Prop :=
  ∀ D, AuxNs4105 Y D →
    ∃ (u : K) (a : ℕ), AuxNs5700 D u ∧ a + m / μ D ≤ m ∧ auxDef_11757 L p m (D : Set K) (u ^ a • ω)

def AuxNs6264 (Y : AuxNs400 L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → PluriFormInternal L K p m), IndependentRatios2 L p m ω ∧ ∀ i, ennrealNnrealDef Y μ (ω i)

def intermediateFieldDef_10 {E : IntermediateField L K} (X : AuxNs400 L K) (Y : AuxNs400 L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.aux_sym_5398 b q

def intermediateFieldDef_66 (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def intermediateFieldDef_46 (E : IntermediateField L K) : Prop := Nonempty (AuxNs400 L E) ∧ ∃ p, 0 < p ∧ HasTrdeg2 L E p ∧
  ∀ (X : AuxNs400 L K) (Y : AuxNs400 L E), auxDef_92 X → auxDef_92 Y → intermediateFieldDef_10 X Y → AuxNs6264 Y (intermediateFieldEnnrealNnrealDef X 1 E) p

variable (L K) in
def intermediateFieldDef_21 : Prop := ∀ E : IntermediateField L K, intermediateFieldDef_66 E → ¬ intermediateFieldDef_46 E

def aux_decl_369 (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def aux_decl_313 (X : AuxNs400 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b)) : Set K :=
  {w | ∃ s a : X.aux_sym_7565 b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure AuxNs4000 (X : AuxNs400 L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  aux_sym_1705 : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def aux_decl_196 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriFormInternal L K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD_2 L p τ : PluriFormInternal L K p m)

def auxDef_6025 (X : AuxNs400 L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : AuxNs400 L K} (Δ : AuxNs4000 X)

def aux_sym_4716 (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure AuxNs4806 (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : aux_decl_369 (X.aux_sym_5398 b q) z = aux_decl_313 X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, aux_decl_369 (X.aux_sym_5398 b q) (aux_sym_4716 Δ b j) = aux_decl_369 (X.aux_sym_5398 b q) ![(ι j).elim 1 z]

def auxDef_6863 (n : ℕ) : Prop := HasTrdeg2 L K n ∧ auxDef_92 X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.aux_sym_7565 b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), AuxNs4806 Δ b q z ι

def ennrealNnrealISupDef (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (aux_sym_4716 Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def intermediateFieldDef_35 (E : IntermediateField L K) : Prop := Nonempty (AuxNs400 L E) ∧ ∃ p, 0 < p ∧ HasTrdeg2 L E p ∧
  ∀ Y : AuxNs400 L E, auxDef_92 Y → AuxNs6264 Y (intermediateFieldEnnrealNnrealDef X (ennrealNnrealISupDef Δ) E) p

def intermediateFieldDef_12 : Prop := ∀ E : IntermediateField L K, intermediateFieldDef_66 E → ¬ intermediateFieldDef_35 Δ E

def cardOptionSumDef_3 (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : PluriFormInternal L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => wedgeD_2 L p (z ∘ J e) : PluriFormInternal L K p m)

def auxDef_14018 (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 L p m (fun i => aux_decl_196 L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.aux_sym_7565 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), AuxNs4806 Δ b q z ι ∧ cardOptionSumDef_3 Δ (X.aux_sym_5398 b q) z ι (aux_decl_196 L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def numberFieldPlaceIdealDef_6 [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  auxDef_6025 X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def AuxNs4708 (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  auxDef_6025 X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def mvpolyDef_2 {E : IntermediateField L K} (Y : AuxNs400 L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def AuxNs3113 {E : IntermediateField L K} (Y : AuxNs400 L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, mvpolyDef_2 X Y y Q.rep}.Finite

def mvpolyAlgHomAevalDef_19 {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def auxDef_6439 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | auxDef_6025 X (algebraMap F L ∘ y)} → intermediateFieldDef_21 L K

def intermediateFieldMvpolyAlgHomDef_4 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (E : IntermediateField L K) (Y : AuxNs400 L E), auxDef_92 X → intermediateFieldDef_46 E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      AuxNs3113 X Y G {y : Fin (X.M + 1) → F | auxDef_6025 X (algebraMap F L ∘ y)}

def intermediateFieldNumberFieldPlaceDef_10 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (n : ℕ), auxDef_6863 Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | numberFieldPlaceIdealDef_6 Δ S y} → intermediateFieldDef_12 Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | AuxNs4708 Δ T y} → intermediateFieldDef_12 Δ

def intermediateFieldNumberFieldPlaceDef_7 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (n : ℕ) (E : IntermediateField L K) (Y : AuxNs400 L E), auxDef_6863 Δ n → intermediateFieldDef_35 Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      AuxNs3113 X Y G {y | numberFieldPlaceIdealDef_6 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      AuxNs3113 X Y G {y | AuxNs4708 Δ T y}

def intermediateFieldNumberFieldPlaceDef_6 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (n : ℕ), 0 < n → auxDef_6863 Δ n → AuxNs6264 X (ennrealNnrealISupDef Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      mvpolyAlgHomAevalDef_19 G {y | numberFieldPlaceIdealDef_6 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      mvpolyAlgHomAevalDef_19 G {y | AuxNs4708 Δ T y}

def numberFieldPlaceFinrankDef_74 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : AuxNs400 L K) (Δ : AuxNs4000 X) (n : ℕ) (E : IntermediateField L K) (Y : AuxNs400 L E), auxDef_6863 Δ n →
  intermediateFieldDef_35 Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        numberFieldPlaceIdealDef_6 Δ S y → mvpolyDef_2 X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def intermediateFieldDef_63 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (n : ℕ), auxDef_6863 Δ n →
  (intermediateFieldDef_12 Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), auxDef_14018 Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (AuxNs400 L E) → HasTrdeg2 L E p → (intermediateFieldDef_35 Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), auxDef_14018 Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def intermediateFieldAlgHomDef_24 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (AuxNs400 L K) → (intermediateFieldDef_21 L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios2 L p m (fun i => aux_decl_196 L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → auxDef_11757 L p m (O : Set K) (aux_decl_196 L m τ (f i))) ∧
    (intermediateFieldDef_21 L K ↔ ∀ E : IntermediateField L K, ¬ intermediateFieldDef_46 E)

end aux_sym_5167.AuxNs4562
