import Proofs.Scheme.SchemeNumberFieldFinrank2
import Proofs.Scheme.MeasureIntegralSchemeDefs
import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs
import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure AuxStruct41 : Prop extends Scheme.AuxStruct70 where
  aux_sym_5632 : AuxNs6291.AuxNs2638
  aux_sym_9413 : algHomDef_38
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

theorem AuxStruct41.aux_lem_276 (k : AuxStruct41) : AuxStruct205 := { k, k.toAuxStruct70 with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure SubalgebraLogStruct {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  aux_sym_4111 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  aux_sym_940 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, AuxNs2369.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, AuxNs2369.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, AuxNs2369.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def AuxNs376 (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.AuxNs4698 O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def aux_decl_422 (m : ℕ) : Set K := {φ | aux_sym_8954 d m φ ∧ ∀ O ≠ ⊤, AuxNs376 d O m φ}

def AuxNs146 (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, aux_sym_8954 d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def aux_decl_856 {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, SubalgebraLogStruct d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, AuxNs2369.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def auxDef_11317 : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), aux_decl_856 d B θ

def AuxNs5324 (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), AuxNs146 d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → integralRingHomComplexDef σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, AuxNs376 d (aux_decl_65 v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def auxDef_13243 {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (matrixDetComplexDef_13 m (integralRingHomComplexDef_2 σ m s t)).toReal

def AuxStruct203 : Prop := schemeNumberFieldDef_2 fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  AuxStruct170 f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (aux_decl_105 C i U h) ∧
    SubalgebraLogStruct d B θ ∧ ∀ a, d (aux_decl_105 C i U h a) = aux_decl_105 C i U h (δ a) * θ

def derivationDef_138 : Prop := auxDef_13539 fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    auxDef_11317 d ∧ ∀ φ, φ • aux_decl_196 E m (D E _ t) ∈ auxDef_6 C f i m ↔ φ ∈ aux_decl_422 d m

def numberFieldFinrankDef_11 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : AuxNs2369 E), 2 ≤ C.aux_sym_2928 →
  finrank E (C.submoduleIInfDef_2 ∅ 1) = C.aux_sym_2928 ∧ ∀ m ≥ 2, finrank E (C.submoduleIInfDef_2 ∅ m) = (2 * m - 1) * (C.aux_sym_2928 - 1)

def numberFieldDerivationDef_2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : AuxNs2369 E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (auxDef_6386 C m h ↔ AuxNs5324 d t m h)

def AuxNs450 : Prop := intermediateFieldNumberFieldDerivationDef fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, SubalgebraLogStruct d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    AuxNs376 d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def auxDef_208 : Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, aux_decl_856 d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ aux_decl_422 d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, SubalgebraLogStruct d B θ → φ ∈ aux_decl_422 d m → φ / θ ^ m ∈ B

def auxDef_11645 : Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), AuxNs146 d m s

def AuxNs460 : Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ d _ m => auxDef_11317 d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = aux_decl_422 d m ∧ M.FG ∧ ∀ φ, aux_sym_8954 d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def submoduleAlgHomDef_7 : Prop := intermediateFieldNumberFieldDerivationDef fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => auxDef_11317 d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' aux_decl_422 d m),
    AuxNs376 d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' aux_decl_422 d m)

def AuxStruct2 : Prop := numberFieldDerivationDef_7 fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, integralRingHomComplexDef_2 σ m s t (fun j => σ (c j)) = integralRingHomComplexDef σ m (∑ j, c j • s j) t) ∧
  (∀ c, integralRingHomComplexDef_2 (ComplexEmbedding.conjugate σ) m s t (star c) = integralRingHomComplexDef_2 σ m s t c) ∧
    (AuxNs146 d m s → aux_decl_937 m (integralRingHomComplexDef_2 σ m s t))

def aux_sym_10408 : Prop := intermediateFieldNumberFieldDerivationDef fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (auxDef_3164 L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, AuxNs376 d (O.comap (algebraMap E L)) m φ → AuxNs376 d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (AuxNs146 d m s → AuxNs146 d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      integralRingHomComplexDef_2 τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = integralRingHomComplexDef_2 (τ.comp (algebraMap E L)) m s t

def finrankAlgHomDef_3 : Prop := intermediateFieldNumberFieldDerivationDef fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  AuxNs5324 d' (algebraMap K K' t) m (finrank E L * h) → AuxNs5324 d t m h

def finrankSubmoduleAlgHomDef_4 : Prop := intermediateFieldNumberFieldDerivationDef fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => auxDef_11317 d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = aux_decl_422 d m → AuxNs146 d m s → (∀ j, s j ∈ M) →
    AuxNs5324 d' (algebraMap K K' t) m (finrank E L * auxDef_13243 M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, AuxNs5324 d' (algebraMap K K' t) m h → finrank E L * auxDef_13243 M m s t ≤ h)

def auxDef_14075 : Prop := AuxStruct41 → Integral
def AuxNs1326 : Prop := AuxStruct41 → Integral → AuxStruct203
def auxDef_10510 : Prop := AuxStruct41 → Integral → aux_sym_280
def auxDef_6921 : Prop := AuxStruct41 → Integral → AuxStruct203 → aux_sym_280 → auxDef_208 → derivationDef_138
def auxDef_6703 : Prop := AuxStruct41 → Integral → AuxStruct203 → aux_sym_280 → auxDef_208 → AuxNs460 → derivationDef_138 → submoduleDef_79
def auxDef_8603 : Prop := AuxStruct41 → numberFieldFinrankDef_11
def auxDef_9546 : Prop := AuxStruct41 → numberFieldPlaceDef_15 → numberFieldDerivationDef_2
def auxDef_4372 : Prop := AuxStruct41 → AuxNs450
def auxDef_2929 : Prop := AuxStruct41 → numberFieldPlaceDef_15 → AuxNs450 → auxDef_208
def auxDef_344 : Prop := AuxStruct41 → auxDef_11645
def auxDef_3374 : Prop := AuxStruct41 → auxDef_208 → auxDef_11645 → aux_sym_388 → AuxNs460
def auxDef_3941 : Prop := AuxStruct41 → ringHomComplexDef_19 → auxDef_10291 → AuxStruct2
def auxDef_5460 : Prop := AuxStruct41 → AuxNs450 → AuxNs3089 → auxDef_208 → submoduleAlgHomDef_7
def auxDef_953 : Prop := AuxStruct41 → aux_sym_10408
def auxDef_5411 : Prop := numberFieldPlaceDef_15 → AuxStruct2 → aux_sym_10408 → finrankAlgHomDef_3
def auxDef_12248 : Prop := numberFieldPlaceDef_15 → AuxNs460 → submoduleAlgHomDef_7 → AuxNs73 → AuxStruct2 → matrixDetRingHomDef_3 → aux_sym_10408 → finrankSubmoduleAlgHomDef_4
def auxDef_3928 : Prop := idealAlgHomDef_12
def auxDef_390 : Prop := AuxStruct41 → auxDef_8931
def auxDef_9663 : Prop := AuxStruct41 → auxDef_266
def auxDef_2390 : Prop := AuxStruct41 → idealAlgHomDef_12 → schemeAlgHomDef_16 → schemeDef_101
def auxDef_3206 : Prop := AuxStruct41 → Integral → AuxStruct203 → auxDef_11711 → AuxNs395 → schemeNumberFieldCardDef
def auxDef_8677 : Prop := AuxStruct41 → Integral → AuxStruct203 → auxDef_11711 → AuxNs395 → auxDef_266 → schemeDef_101 → schemeNumberFieldCardDef → schemeNumberFieldSumDef
def auxDef_8431 : Prop := auxDef_11711 → schemeNumberFieldSumDef → auxDef_7692 → finrankDef_23

end aux_sym_5167.AuxNs6225.aux_sym_956
