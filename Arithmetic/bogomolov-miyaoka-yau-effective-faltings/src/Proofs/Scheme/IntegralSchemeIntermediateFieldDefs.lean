import Proofs.Integration.IntegralIntermediateFieldNumberField2
import Proofs.Scheme.SchemeIntermediateFieldNumberField15

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure AuxStruct70 : Prop where
  aux_sym_4681 : aux_sym_8238
  centre : AuxNs2369.AuxNs4442
  sections : auxDef_208
  fld_734 : AuxNs1403
  fld_2908 : auxDef_5210
  fld_1081 : AuxNs1134
  fld_113 : intermediateFieldRingHomAlgHomDef_6
  fld_464 : numberFieldRingHomComplexDef_9
  fld_349 : ringHomComplexDef_60
  powers : auxDef_2810
  fld_907 : subalgebraDef_4
  aux_sym_4098 : AuxNs2341
  standard : finrankLinearMapDef_2
  aux_sym_6411 : subringDef_28
  fld_39 : finrankAlgHomDef_4
  aux_sym_10763 : AuxNs3093
  rank : AuxNs409.AuxNs257
  cramer : AuxNs409.AuxNs1834
  AuxNs5108 : AuxNs409.aux_sym_7744
  fld_579 : AuxNs409.AuxNs4564

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def AuxNs4698 (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure AuxStruct46 (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  aux_sym_4111 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  aux_sym_940 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, AuxNs2369.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, AuxNs2369.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def AuxNs6466 (h : Fin n → K) : Prop :=
  ∀ W, AuxNs4698 O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure aux_decl_856 (ν : ℕ) : Prop where
  patch : ∀ i, AuxStruct46 O d (B i) (θ i)
  cover : ∀ W, AuxNs4698 O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ AuxNs6466 O d B θ ch (∑ k, a k • h k)

def aux_sym_8954 (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, AuxNs2369.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def AuxNs146 (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, aux_sym_8954 d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def auxDef_10119 (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def numberFieldDerivationAlgHomDef_2 (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F aux_sym_7787]
    [Algebra K₀ K] [Algebra aux_sym_7787 K] (_ : Frame aux_sym_7787 K), Derivation F K₀ K₀ → Prop) : Prop :=
  numberFieldDef_95 fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (X : Frame aux_sym_7787 K) (d : Derivation F K₀ K₀),
    adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def AuxNs137 : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def derivationRingHomDef : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → auxDef_4549 δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def derivationIdealLocalizationDef : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising2 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def linIndepAlgHomCardDef : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def auxDef_85 : Prop := auxDef_10119 fun {F K} _ _ _ _ O d => ∀ B θ, AuxStruct46 O d B θ →
  (∃ W : ValuationSubring K, AuxNs4698 O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def AuxNs460 : Prop := auxDef_10119 fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, aux_decl_856 O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, aux_sym_8954 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, AuxNs146 O d B θ w G

def AuxNs464 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def auxDef_128 : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def aux_sym_223 : Prop := auxDef_10119 fun {_ K} _ _ _ _ O d => ∀ B θ, AuxStruct46 O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, AuxNs4698 O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def aux_sym_2892 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ aux_sym_5398 x ↔ f ∈ aux_sym_5398 (i x)) ∧
      ∀ y, (∀ a : O, (aux_sym_391 t a)⁻¹ ∈ aux_sym_5398 y) → y ∈ Set.range i

def schemeRingHomAlgHomDef_6 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a) → (∀ x f, e f ∈ aux_sym_5398 x ↔ f ∈ aux_sym_5398 (i x)) →
  (∀ y, (∀ a : O, (aux_sym_391 t a)⁻¹ ∈ aux_sym_5398 y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' aux_decl_58 U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, AuxNs2369.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, AuxNs2369.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def AuxNs4935 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart2 t U θ → ∃ B θ', AuxStruct46 O d B θ' ∧ (B : Set C.field) = e '' aux_decl_58 U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ aux_decl_58 U, AuxNs5534 y (e.symm (d (e b) / θ'))

def AuxNs6103 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → schemeDef_136 C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), aux_decl_856 O d B θ ch ν

def numberFieldDef_41 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (O : ValuationSubring F), O ≠ ⊤ →
  C.schemeDef_3 O → schemeDef_136 C O 0

def numberFieldDerivationAlgHomDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • aux_decl_196 F m (D F _ t) ∈ C.submoduleIInfDef_2 ∅ m ↔ aux_sym_8954 d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.aux_sym_4531 ↔ aux_sym_8954 d 1 φ) ∧
    ∀ (m : ℕ) φ v, IsLogarithmic2 (φ • aux_decl_196 F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def AuxNs92 : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (aux_sym_7787 ≃ₐ[F] aux_sym_7787) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent aux_sym_7787 (algebraMap K₀ K ∘ e)

def algHomDef_251 : Prop := numberFieldDerivationAlgHomDef_2 fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  aux_sym_8954 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def finrankSubmoduleLinIndepDef_3 : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span aux_sym_7787 (algebraMap K₀ K '' {φ | aux_sym_8954 d w φ}) ∧ finrank aux_sym_7787 (X.R 1 0) = aux_sym_2928 aux_sym_7787 K ∧
    (2 ≤ w → 2 ≤ aux_sym_2928 aux_sym_7787 K → ∃ e : Fin (dim (aux_sym_2928 aux_sym_7787 K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, aux_sym_8954 d w φ ↔ φ ∈ Submodule.span F (.range e))

def algHomSubfieldDef : Prop := ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue aux_sym_7787 ℝ), adjoin aux_sym_7787 (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap aux_sym_7787 K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, algHomDef_30 V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def algHomFinsetSumDef_8 : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, AuxStruct46 O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), AuxNs146 O d B θ w G →
  ∀ v : AbsoluteValue aux_sym_7787 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → aux_sym_7787) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, algHomDef_30 V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def placeAlgHomDef : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : AuxNs1909 F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ aux_sym_2928 aux_sym_7787 K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.AuxNs243 F y ↔ y ∈ Set.range (algebraMap K₀ K)) → aux_decl_856 O d B θ ch ν → auxDef_2616 C X (aux_sym_2928 aux_sym_7787 K) l ν

def integralPolyTraceDef_2 : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : aux_sym_7787 →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial aux_sym_7787), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen aux_sym_7787 X.x) p =
    Algebra.trace aux_sym_7787⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      integralRingHomComplexDef (σ.comp (algebraMap F aux_sym_7787)) m φ t

def ringHomAlgHomComplexDef_3 : Prop := numberFieldDerivationAlgHomDef_2 fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F aux_sym_7787] (n : ℕ)
  (C : AuxNs1909 F K n) (σ : aux_sym_7787 →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.AuxNs243 F y → y ∈ Set.range (algebraMap K₁ K)) → integralRingHomComplexDef (σ.comp (algebraMap E aux_sym_7787)) m φ t ≤ 1 →
    integralPolyTraceDef C X σ m (algebraMap K₁ K φ)

def mvpolyFinrankAlgHomDef_2 : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), AuxNs3650 n z G →
  ∃ C : AuxNs1909 F K n, finrank ℚ F * C.H ≤ numberFieldMvpolyCoeffDef G ∧ 0 ≤ C.H ∧ (∀ y, C.AuxNs243 F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E aux_sym_7787], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap aux_sym_7787 K (up a)), C.AuxNs243 E y

def numberFieldDef_99 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : AuxNs2369 E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • aux_decl_196 E m (D E _ t) = (s * c) • aux_decl_196 E m (D E _ t') ∧ ∀ σ, C.aux_sym_127 σ m s t = integralRingHomComplexDef σ m (s * c) t'

def AuxStruct14 : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), auxDef_3164 F K₀ → auxDef_3164 E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F aux_sym_7787) (_ : Algebra E aux_sym_7787) (_ : Algebra aux_sym_7787 K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F aux_sym_7787 K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E aux_sym_7787 K) (_ : AuxNs699 aux_sym_7787 K)
    (X : Frame aux_sym_7787 K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def auxDef_4296 : Prop := AuxNs137
def auxDef_13709 : Prop := AuxStruct70 → derivationRingHomDef
def auxDef_10599 : Prop := AuxStruct70 → derivationIdealLocalizationDef
def auxDef_5239 : Prop := linIndepAlgHomCardDef
def AuxNs5838 : Prop := AuxStruct70 → AuxNs137 → auxDef_85
def auxDef_3374 : Prop := AuxNs137 → auxDef_85 → AuxNs460
def auxDef_6145 : Prop := AuxNs464
def auxDef_12422 : Prop := auxDef_128
def AuxNs6128 : Prop := AuxNs137 → auxDef_128 → aux_sym_223
def auxDef_4377 : Prop := aux_sym_2892
def auxDef_2587 : Prop := AuxStruct70 → schemeRingHomAlgHomDef_6
def auxDef_1561 : Prop := AuxStruct70 → AuxNs137 → derivationRingHomDef → derivationIdealLocalizationDef → aux_sym_2892 → schemeRingHomAlgHomDef_6 → AuxNs4935
def auxDef_11532 : Prop := AuxStruct70 → AuxNs137 → linIndepAlgHomCardDef → AuxNs4935 → AuxNs6103
def auxDef_6092 : Prop := AuxStruct70 → AuxNs137 → numberFieldDef_41
def auxDef_1322 : Prop := AuxStruct70 → numberFieldDerivationAlgHomDef
def auxDef_12654 : Prop := AuxStruct70 → AuxNs92
def auxDef_14043 : Prop := AuxNs2638 → AuxStruct70 → algHomDef_251
def auxDef_13140 : Prop := AuxNs2638 → AuxNs92 → algHomDef_251 → finrankSubmoduleLinIndepDef_3
def auxDef_934 : Prop := algHomSubfieldDef
def auxDef_11016 : Prop := AuxNs137 → auxDef_128 → AuxNs92 → algHomSubfieldDef → algHomFinsetSumDef_8
def auxDef_3153 : Prop := AuxNs137 → AuxNs460 → AuxNs464 → aux_sym_223 → finrankSubmoduleLinIndepDef_3 → algHomFinsetSumDef_8 → placeAlgHomDef
def auxDef_13003 : Prop := AuxStruct70 → integralPolyTraceDef_2
def auxDef_10111 : Prop := AuxNs2638 → AuxStruct70 → integralPolyTraceDef_2 → ringHomAlgHomComplexDef_3
def auxDef_13860 : Prop := AuxNs92 → mvpolyFinrankAlgHomDef_2
def auxDef_7836 : Prop := AuxStruct70 → numberFieldDef_99
def auxDef_3401 : Prop := AuxNs2638 → AuxStruct70 → AuxStruct14
def AuxNs5878 : Prop := AuxStruct70 → AuxNs6103 → numberFieldDef_41 → numberFieldDerivationAlgHomDef → AuxNs92 → finrankSubmoduleLinIndepDef_3 → placeAlgHomDef → ringHomAlgHomComplexDef_3 → mvpolyFinrankAlgHomDef_2 →
  numberFieldDef_99 → AuxStruct14 → (∀ g, 2 ≤ g → numberFieldMvpolyFinrankDef_65 g) → numberFieldDef_202 → numberFieldFinrankFinsetDef_23

end aux_sym_5167.AuxNs6225.Scheme
