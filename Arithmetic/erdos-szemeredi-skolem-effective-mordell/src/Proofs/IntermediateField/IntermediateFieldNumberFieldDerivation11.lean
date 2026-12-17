module
public import Proofs.Scheme.SchemeIntermediateFieldNumberField
public import Proofs.NumberField.NumberFieldMatrixFinrank32
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module AuxNs6654
open scoped Nat

def AuxNs3246 : Prop := numberFieldLocalizationSubmonoidDef fun L R _ _ _ A 𝒩 => 𝒩.schemeAlgHomDef_3 → ∀ O : Subalgebra (𝓞 L) A.auxDef_212,
  IsSmoothPlaceInternal L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.aux_sym_5398 z ⊆ O

def algHomDef_185 : Prop := numberFieldLocalizationSubmonoidDef fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.auxDef_212, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.aux_sym_5398 z ⊆ O

def localRingSubalgebraDef (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def AuxNs778 : Prop := numberFieldLocalizationSubmonoidDef fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.auxDef_212,
  localRingSubalgebraDef L O ∧ 𝒩.aux_sym_5398 z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def AuxNs6232 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → localRingSubalgebraDef L B →
    (∀ O, IsSmoothPlaceInternal L O → B ≤ O → RegularOnInternal L O ω) → RegularOnInternal L B ω

def AuxNs112 : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : AuxNs6036 L) (𝒩 : AuxNs4412 A R), 𝒩.schemeAlgHomDef_3 ∧ IsProper 𝒩.hom

def AuxNs1451 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : AuxNs6036 L), ∃ (A' : AuxNs6036 L') (ψ : A.auxDef_212 →+* A'.auxDef_212),
    IsCompositumInternal a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure AuxStruct170 (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : IsSmoothPlaceInternal L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def numberFieldAlgHomDef_15 (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    IsCompositumInternal (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → IsAbovePlaceInternal w w' →
      P L' K' w'

def AuxNs3081 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), AuxStruct170 w O T → numberFieldAlgHomDef_15 K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', AuxStruct170 w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def AuxNs4709 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → numberFieldMvpolyCoeffDef_3 w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ AuxStruct170 w O' T

def AuxNs444 (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬numberFieldAlgHomDef_15 K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        AuxStruct170 w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def intermediateFieldNumberFieldDerivationDef_3 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, AuxStruct170 w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def auxDef_12518 : Prop := AuxNs444 (· < ·) fun _ _ => 1
def auxDef_13264 : Prop := AuxNs444 (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def ringHomAlgHomDef_43 {ι : Type} (m : AuxNs1953 L K g) (y : ι → L) (a : L) : Prop :=
  AuxNs50 L K fun L' K' _ _ _ _ _ => ∀ c ∈ smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def AuxNs1945 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : aux_sym_10374 g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
  (m m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (aux_sym_5276 hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → numberFieldKaehlerMvpolyDef hM ρ y m₀ N₁ →
  intermediateFieldMvpolyFinrankDef hM ρ δ → m.aux_sym_198 = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • m₀.aux_sym_198 →
  (∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ringHomAlgHomDef_43 m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def auxDef_10208 (m : AuxNs1953 L K g) : Prop :=
  AuxNs50 L K fun L' K' _ _ _ _ _ => ∃ c ∈ smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K'), c ≠ 0

def auxDef_326 (m : AuxNs1953 L K g) (H : ℝ) : Prop :=
  AuxNs50 L K fun L' K' _ _ _ _ _ => auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H

def AuxNs1097 : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : AuxNs1953 L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.AuxNs315 →
  auxDef_10208 m → ringHomAlgHomDef_43 m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.integralRingHomAlgHomDef s).toReal / 2) → auxDef_326 m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def AuxNs4712 : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : AuxNs1953 K E g) (m' : AuxNs1953 L E' g),
  IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))) →
    (auxDef_10208 m' ↔ auxDef_10208 m) ∧ ∀ H, auxDef_326 m' H → auxDef_326 m H

def auxDef_17 : Prop := numberFieldFinrankDef_82 (fun _ _ _ => 0) fun _ _ _ _ m _ => auxDef_10208 m

def AuxNs585 (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : aux_sym_10374 g M → L), ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    mvpolyMatrixIdealDef_3 L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), mvpolyMatrixRingHomDef_8 L i τ M F ρ →
      ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 → auxDef_10208 m →
        auxDef_326 m (2 * logHeight y / finrank ℚ L + C g M)

def numberFieldFinrankAlgHomDef_27 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AuxNs1953 L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.AuxNs315 →
    auxDef_326 m H → m.ringHomComplexLogDef ≤ ((finrank ℚ L * H : ℝ) : EReal)

def aux_sym_9884 (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := auxDef_11521 M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def auxDef_10473 : Prop := AuxNs3246 → algHomDef_185 → AuxNs778 → AuxNs6232 → aux_decl_789
def AuxNs2128 : Prop := intermediateFieldNumberFieldAlgHomDef_3 → AuxNs4709 → auxDef_12518
def AuxNs816 : Prop := AuxNs4709 → intermediateFieldNumberFieldDerivationDef_3
def AuxNs2417 : Prop := intermediateFieldDerivationFinrankDef_3 → intermediateFieldNumberFieldDerivationDef_3 → auxDef_13264
def auxDef_3686 : Prop := intermediateFieldNumberFieldAlgHomDef_3 → intermediateFieldNumberFieldAlgHomDef_5 → numberFieldAlgHomDef_9 → AuxNs4709 → AuxNs3081 →
  auxDef_12518 → auxDef_13264 → AuxNs1945
def AuxNs2476 : Prop := mvpolyMatrixRingHomDef_25 → numberFieldMvpolyMatrixDef_55 → galoisIntermediateFieldNumberFieldDef_8 → intermediateFieldNumberFieldMvpolyDef_23 →
  numberFieldRingHomAlgHomDef → AuxNs4712 → auxDef_17
def logSqrtDef_7 : Prop := AuxNs1945 → AuxNs1097 → AuxNs4712 →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), auxDef_6120 L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_4 g M hM) → AuxNs585 (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def AuxNs2487 : Prop := AuxNs4712 → auxDef_17 → auxDef_4270 → intermediateFieldNumberFieldMvpolyDef_23 →
  numberFieldRingHomAlgHomDef → auxDef_6242 → intermediateFieldNumberFieldMatrixDef_5 →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), AuxNs6656.numberFieldMatrixFinrankDef_2 M₁ C₁ → (AuxNs585 M₂ fun g M => C₂ g M) →
    AuxNs2072 (aux_sym_9884 M₁ M₂ C₁ C₂)
def auxDef_12928 : Prop := aux_decl_789 → ∀ C, AuxNs2072 C → numberFieldRingHomAlgHomDef_6 C
def AuxNs6285 : Prop := AuxNs3081 → numberFieldAlgHomComapDef → intermediateFieldNumberFieldIdealDef_2 → numberFieldFinrankAlgHomDef_27

end aux_sym_5167.aux_sym_6953.AuxNs4886
