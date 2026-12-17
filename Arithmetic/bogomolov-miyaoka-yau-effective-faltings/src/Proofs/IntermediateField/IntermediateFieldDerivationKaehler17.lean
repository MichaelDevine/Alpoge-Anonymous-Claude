import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace62

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 IntermediateField
open scoped ENNReal

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def AuxNs670 (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def auxDef_131 (O : ValuationSubring K) (π : K) : Prop :=
  AuxNs5700 O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def aux_decl_277 (Y' Y : AuxNs400 L K) : Prop := ∀ b', ∃ b, Y.aux_sym_7565 b ≤ Y'.aux_sym_7565 b'

def intermediateFieldAlgHomComapDef_5 (X : AuxNs400 L K) {E : IntermediateField L K} (Y : AuxNs400 L E) : Prop := ∀ O, AuxNs4105 X O →
  O.comap (algebraMap E K) = ⊤ ∨ AuxNs4105 Y (O.comap (algebraMap E K))

def AuxNs1177 {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def aux_sym_14 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def aux_sym_343 {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace AuxNs4000
variable {X : AuxNs400 L K} (Δ : AuxNs4000 X)

variable (X) in
def empty : AuxNs4000 X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def aux_decl_540 (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def AuxNs19 {p m : ℕ} (O : ValuationSubring K) (ω : PluriFormInternal L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (aux_sym_5829 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (aux_sym_5829 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.aux_decl_540 O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.aux_decl_540 O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (aux_sym_5829 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_2 L p (z a e) : PluriFormInternal L K p m)

def algHomDef_213 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 L p m (fun i => aux_decl_196 L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.AuxNs19 O (aux_decl_196 L m τ (f i))

end AuxNs4000

def derivationAlgHomDef_35 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ aux_sym_343 D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / aux_sym_343 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j))

def AuxNs134 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : PluriFormInternal L K p m), ∃ f, ω = aux_decl_196 L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : PluriFormInternal L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => wedgeD_2 L p (z e)) = ∏ e, aux_sym_14 D (z e)

def auxDef_9117 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : AuxNs400 L K),
  ∃ Y' : AuxNs400 L K, auxDef_92 Y' ∧ aux_decl_277 Y' Y

def aux_sym_7744 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ),
  HasTrdeg2 L K n → auxDef_92 X → ∀ b, kaehlerLocalizationSubalgebraDef n (X.aux_sym_7565 b)

def auxDef_13270 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.aux_sym_7565 b)), HasTrdeg2 L K n → auxDef_92 X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, aux_decl_369 (X.aux_sym_5398 b q) z = aux_decl_313 X b q

def auxDef_5462 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.aux_sym_7565 b)) (z : Fin n → K), q.asIdeal.IsMaximal → aux_decl_369 (X.aux_sym_5398 b q) z = aux_decl_313 X b q →
    ∀ w ∈ X.aux_sym_5398 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.aux_sym_5398 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def auxDef_11861 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (AuxNs400 L K) → ∃ n, HasTrdeg2 L K n

def AuxNs4442 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.aux_sym_7565 b)), q.asIdeal.IsMaximal ∧ X.aux_sym_5398 b q ⊆ O

def AuxNs137 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (O : ValuationSubring K),
  AuxNs4105 X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, auxDef_131 O π

def aux_sym_6159 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ)
  (O : ValuationSubring K), HasTrdeg2 L K n → auxDef_92 X → AuxNs4105 X O → mvpolyAlgHomAevalDef_18 L n O

def auxDef_8291 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.aux_sym_7565 b)) (w : K), HasTrdeg2 L K n → auxDef_92 X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.aux_sym_5398 b p → w ∈ O) → w ∈ X.aux_sym_5398 b q

def auxDef_81 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (a : K), a ≠ 0 →
  {O | AuxNs4105 X O ∧ O.valuation a ≠ 1}.Finite

def alg_hom_aux : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), HasTrdeg2 L K n → HasTrdeg2 L E p → mvpolyAlgHomAevalDef_18 L n O → O.comap (algebraMap E K) ≠ ⊤ →
    mvpolyAlgHomAevalDef_18 L p (O.comap (algebraMap E K))

def AuxNs304 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : AuxNs400 L K) (T : Finset K),
  ∃ Y' : AuxNs400 L K, aux_decl_277 Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.aux_sym_7565 b ∨ z⁻¹ ∈ Y'.aux_sym_7565 b

def auxDef_230 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), HasTrdeg2 L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def auxDef_4072 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : AuxNs400 L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), HasTrdeg2 L K p → auxDef_92 Y → O ≠ ⊤ → (∀ a ∈ Y.aux_sym_7565 b, a ∈ O) →
  AuxNs670 L O z → (∀ i, ∃ g ∈ Y.aux_sym_7565 b, ∃ h ∈ Y.aux_sym_7565 b, O.valuation h = 1 ∧ z i = g / h) → AuxNs4105 Y O

def intermediateFieldFinsetDef_3 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (E : IntermediateField L K) (Y : AuxNs400 L E) (n p : ℕ), HasTrdeg2 L K n → HasTrdeg2 L E p → auxDef_92 X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, AuxNs4105 X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), AuxNs670 L O fun i => (Y.x (σ i) : K)

def auxDef_6585 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (E : IntermediateField L K), auxDef_92 X → Nonempty (AuxNs400 L E) → ∃ Y : AuxNs400 L E, auxDef_92 Y ∧ intermediateFieldAlgHomComapDef_5 X Y

def AuxNs5668 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.aux_sym_7565 b)) (z : Fin n → K), HasTrdeg2 L K n → q.asIdeal.IsMaximal →
  aux_decl_369 (X.aux_sym_5398 b q) z = aux_decl_313 X b q → ∃ D : Fin n → Derivation L K K, AuxNs1177 D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.aux_sym_5398 b p, D i w ∈ X.aux_sym_5398 b p

def auxDef_39 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), AuxNs1177 D z → aux_decl_196 L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, aux_sym_14 (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => wedgeD_2 L p (z ∘ J e) : PluriFormInternal L K p m)

def AuxNs423 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, wedgeD_2 L p y = j • wedgeD_2 L p τ ∧
    ∀ D : Fin p → Derivation L K K, aux_sym_14 D (fun i => (y i : K)) = j * aux_sym_14 D fun i => (τ i : K)

def intermediateFieldDef_7 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (IndependentRatios2 L p m (fun i => aux_decl_196 L m τ (f i)) ↔
    IndependentRatios2 L p m fun i => aux_decl_196 L m (fun a => (τ a : K)) (f i : K))

def intermediateFieldDerivationSumDef_3 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → auxDef_11757 L p m S (aux_decl_196 L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, aux_sym_14 (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, aux_sym_14 (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), HasTrdeg2 L E p →
  (∀ a : L, algebraMap L K a ∈ O) → AuxNs5700 O π → AuxNs5700 (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (aux_sym_14 D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (aux_sym_14 D fun i => (y i : K)) ≤ O.valuation (u : K))

def derivationEnnrealNnrealDef : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (n : ℕ) b (q : PrimeSpectrum (X.aux_sym_7565 b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), AuxNs4806 Δ b q z ι → AuxNs1177 D z → AuxNs4105 X O → X.aux_sym_5398 b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → ennrealNnrealISupDef Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ AuxNs5700 O (z i) ∧ ennrealNnrealISupDef Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def intermediateFieldDef_81 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (Δ : AuxNs4000 X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : AuxNs400 L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.aux_sym_7565 b))
  (z : Fin n → K) ι, auxDef_6863 Δ n → intermediateFieldAlgHomComapDef_5 X Y → IsTranscendenceBasis L τ →
  ennrealNnrealDef Y (intermediateFieldEnnrealNnrealDef X (ennrealNnrealISupDef Δ) E) (aux_decl_196 L m τ g) → q.asIdeal.IsMaximal →
  AuxNs4806 Δ b q z ι → cardOptionSumDef_3 Δ (X.aux_sym_5398 b q) z ι (aux_decl_196 L m (fun a => (τ a : K)) (g : K))

def auxDef_2322 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (Δ : AuxNs4000 X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.aux_sym_7565 b)) (z : Fin n → K) ι (ω : PluriFormInternal L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → AuxNs4806 Δ b q z ι → cardOptionSumDef_3 Δ (X.aux_sym_5398 b q) z ι ω → X.aux_sym_5398 b q ⊆ O →
    Δ.AuxNs19 O ω

def auxDef_9426 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), auxDef_131 O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    auxDef_11757 L p m (O : Set K) (aux_decl_196 L m w (c / (∏ i, w i) ^ m))

def intermediateFieldDef_43 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (p m : ℕ) (E : IntermediateField L K) (Y : AuxNs400 L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  HasTrdeg2 L E p → Δ.algHomDef_213 m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, ennrealNnrealDef Y (intermediateFieldEnnrealNnrealDef X (ennrealNnrealISupDef Δ) E) (aux_decl_196 L m τ (f i))

def intermediateFieldDef_38 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (AuxNs400 L K) → Nonempty (AuxNs400 L E)

def aux_sym_10545 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (Δ : AuxNs4000 X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (AuxNs400 L E) ∧ intermediateFieldDef_66 E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def intermediateFieldDef_75 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (E : IntermediateField L K), intermediateFieldDef_46 E → intermediateFieldDef_35 (AuxNs4000.empty X) E

def auxDef_13646 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (Δ : AuxNs4000 X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), auxDef_6863 Δ n →
    (auxDef_14018 Δ n m τ f ↔ Δ.algHomDef_213 m τ f)

def algHomDef_264 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → intermediateFieldDef_46 (adjoin L {t})

end aux_sym_5167.AuxNs4562
