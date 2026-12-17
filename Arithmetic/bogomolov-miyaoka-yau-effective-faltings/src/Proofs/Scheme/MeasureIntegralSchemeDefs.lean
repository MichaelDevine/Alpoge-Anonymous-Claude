import Proofs.Scheme.MeasureIntegralScheme
import Proofs.Scheme.SchemeIntermediateFieldNumberField15

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure AuxStruct205 : Prop where
  aux_sym_4681 : aux_sym_8238
  centre : AuxNs2369.AuxNs4442
  sections : AuxNs2369.auxDef_208
  fld_1081 : AuxNs1134
  fld_464 : numberFieldRingHomComplexDef_9
  fld_349 : ringHomComplexDef_60
  powers : auxDef_2810
  fld_907 : subalgebraDef_4
  aux_sym_4098 : AuxNs2341
  standard : finrankLinearMapDef_2
  aux_sym_6411 : subringDef_28
  fld_39 : finrankAlgHomDef_4
  rank : AuxNs409.AuxNs257
  cramer : AuxNs409.AuxNs1834
  fld_579 : AuxNs409.AuxNs4564
  aux_sym_7738 : AuxNs2209
  aux_sym_4581 : AuxNs360
  branch : AuxNs2369.AuxNs364
  aux_sym_4316 : AuxNs5779
  fld_2928 : algHomDef_157
  fld_265 : AuxNs409.measurableIntegralFinrankDef
  embed : AuxNs409.AuxNs2275
  fld_1360 : AuxNs409.idealLocalizationDef
  fld_2628 : derivationAevalDef_2
  aux_sym_6782 : AuxNs409.schemeDef_69
  aux_sym_2805 : AuxNs409.AuxNs1781
  aux_sym_4499 : AuxNs409.auxDef_11446
  restrict : AuxNs409.AuxNs206
  aux_sym_8792 : AuxNs409.algHomDef_67
  aux_sym_2667 : AuxNs409.subalgebraDef_8

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def integralRingHomComplexDef_2 (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def aux_decl_65 (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def matrixDetComplexDef_13 (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure aux_decl_937 (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def numberFieldDerivationDef_7 (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := numberFieldDef_95 fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def intermediateFieldNumberFieldDerivationDef (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def schemeNumberFieldDef_2 (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : AuxNs2369 E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : AuxNs2369 E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    AuxNs6188 C f i → P C f i

def Integral : Prop := schemeNumberFieldDef_2 fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (aux_sym_391 f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = aux_decl_105 C i U h a) ∧ (∀ x φ, e φ ∈ aux_sym_5398 x ↔ φ ∈ aux_sym_5398 (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def aux_sym_280 : Prop := schemeNumberFieldDef_2 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, AuxNs2369.Over A W → ∃ j, ∀ h a, aux_decl_105 C i (U (y j)) h a ∈ W

def AuxNs4750 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : AuxNs2369 E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → aux_decl_440 C a σ m s t c = a * integralRingHomComplexDef_2 σ m s t c

def numberFieldPlaceDef_15 : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ aux_decl_65 v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, aux_decl_65 v = O

def AuxNs3089 : Prop := intermediateFieldNumberFieldDerivationDef fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def AuxNs73 : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (aux_decl_65 v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (aux_decl_65 v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def auxDef_69 : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    submoduleCardDef_3 (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def ringHomComplexDef_19 : Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  AuxNs2369.Over E W → φ • aux_decl_196 E m (D E K t) ∈ pluriformsOn_2 E m (W : Set K)) → integralRingHomComplexDef σ m φ t < ⊤

def auxDef_10291 : Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, integralRingHomComplexDef_2 σ m s t (fun j => σ (c j)) = integralRingHomComplexDef σ m (∑ j, c j • s j) t) ∧
  (∀ c, integralRingHomComplexDef_2 (ComplexEmbedding.conjugate σ) m s t (star c) = integralRingHomComplexDef_2 σ m s t c) ∧
    (LinearIndependent E s → (∀ j, integralRingHomComplexDef σ m (s j) t < ⊤) → aux_decl_937 m (integralRingHomComplexDef_2 σ m s t))

def matrixDetRingHomDef_3 : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → aux_decl_937 m N → 0 < matrixDetComplexDef_13 m N ∧ matrixDetComplexDef_13 m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → matrixDetComplexDef_13 m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * matrixDetComplexDef_13 m N) ∧
  matrixDetComplexDef_13 m (fun c => N (star c)) = matrixDetComplexDef_13 m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (matrixDetComplexDef_13 m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (matrixDetComplexDef_13 m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def aux_sym_388 : Prop := numberFieldDef_95 fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, AuxNs2369.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def mvpolyIdealRingHomDef_14 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : auxDef_13011 b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def auxDef_6626 (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → auxDef_4549 δ → P A δ q

def idealAlgHomDef_12 : Prop := auxDef_6626 fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → mvpolyIdealRingHomDef_14 q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def auxDef_8931 : Prop := auxDef_6626 fun A {_ B} _ _ _ _ _ δ q => IsDualising2 δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, mvpolyIdealRingHomDef_14 q (π ^ m)

def schemeAlgHomDef_16 : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (schemeMvpolyIdealDef f y b ↔ mvpolyIdealRingHomDef_14 (hU.primeIdealOf y).asIdeal b)

def auxDef_266 : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), IsNodalChart2 f U θ →
  IsNodalChart2 f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, AuxNs5534 y c ∧ θ = c • θ'

def auxDef_9041 : Prop := schemeNumberFieldDef_2 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, AuxStruct170 f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def AuxNs395 : Prop := schemeNumberFieldDef_2 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), AuxNs409.aux_sym_234 o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (AuxNs409.aux_sym_234 p)).hom.FormallySmooth} ↪
    AuxNs269 f P.asIdeal, ∀ p, AuxNs409.aux_sym_234 (e p).1.1 = AuxNs409.aux_sym_234 p.1

def auxDef_7692 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : AuxNs2369 E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), aux_decl_355 C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (aux_sym_141 l))) (j : C.X ⟶ 𝒴)
      (e : AuxNs269 f l.asIdeal ↪ AuxNs269 g (IsLocalRing.maximalIdeal _)), aux_decl_355 C g j ∧ ∀ q, (e q).1.2 = q.1.2

def auxDef_13459 : Prop := numberFieldPlaceDef_15
def auxDef_13674 : Prop := AuxStruct205 → numberFieldPlaceDef_15 → AuxNs3089
def AuxNs1440 : Prop := numberFieldPlaceDef_15 → AuxNs73
def auxDef_10974 : Prop := numberFieldPlaceDef_15 → AuxNs73 → auxDef_69
def auxDef_13717 : Prop := AuxStruct205 → aux_sym_388
def auxDef_5608 : Prop := matrixDetRingHomDef_3
def auxDef_7122 : Prop := AuxStruct205 → ringHomComplexDef_19
def auxDef_8116 : Prop := AuxStruct205 → auxDef_10291
def auxDef_3494 : Prop := AuxStruct205 → AuxNs4750
def auxDef_8453 : Prop := schemeAlgHomDef_16
def auxDef_12912 : Prop := AuxStruct205 → Integral → auxDef_9041
def auxDef_11181 : Prop := AuxStruct205 → Integral → auxDef_9041 → idealAlgHomDef_12 → auxDef_8931 → schemeAlgHomDef_16 → auxDef_11711
def auxDef_11719 : Prop := AuxStruct205 → Integral → auxDef_11711 → AuxNs395
def auxDef_1216 : Prop := AuxStruct205 → Integral → auxDef_9041 → auxDef_266 → auxDef_7692

end aux_sym_5167.AuxNs6225.aux_sym_956
