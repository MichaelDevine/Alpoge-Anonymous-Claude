module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation12

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open AuxNs4886 Dual AuxNs4104 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def auxDef_3283 : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def valuationRingHomComplexDef : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def algHomComplexDef_22 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (s : aux_sym_3292) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), valuationMvpolyComplexDef s w T) ∧
  ∀ (w : _) (T : J → ℂ), valuationMvpolyComplexDef s w T → AlgebraicIndependent aux_sym_7787 T ∧ (∀ c, w (algebraMap aux_sym_7787 ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, auxDef_11208 T y → ∃ c, w y = s.v c

def AuxNs4363 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField aux_sym_7787 ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation aux_sym_7787 ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation aux_sym_7787 ℂ ℂ) y,
  auxDef_11208 t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField aux_sym_7787 ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def AuxNs5180 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField aux_sym_7787 ℂ), AlgebraicIndependent aux_sym_7787 (Sum.elim u t) →
  ((∀ y ∈ B, auxDef_11208 u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent aux_sym_7787 x →
    (∀ j, auxDef_11208 t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent aux_sym_7787 z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def auxDef_173 {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def galoisValuationNnrealDef (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def AuxNs277 : Prop := galoisValuationNnrealDef fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def algHomDef_12 : Prop := galoisValuationNnrealDef fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → auxDef_173 w (algebraMap E N).fieldRange y

def valuationRingHomSubfieldDef : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ auxDef_173 w E y

def numberFieldValuationSubfieldDef (P : ∀ [Algebra aux_sym_7787 ℂ] (K : aux_decl_563) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra aux_sym_7787 ℂ] (K : aux_decl_563) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), valuationMvpolyComplexDef s w T → E = Subfield.closure (Set.range (aux_sym_363 K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ auxDef_173 w E y) → P K J w T M

def derivationComplexNnrealDef : Prop := numberFieldValuationSubfieldDef fun _ _ _ w T M => ∀ (D : Derivation aux_sym_7787 ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def numberFieldValuationRingHomDef_3 (P : ∀ (K : aux_decl_563) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := numberFieldValuationSubfieldDef fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), AuxNs146 K x → ζ.comp (algebraMap K F) = aux_sym_363 K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def algHomComapDef_8 : Prop := numberFieldValuationRingHomDef_3 fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, AuxNs146 K T ∧ AuxNs4021 (v.comap (algebraMap K F)) v T

def algHomComapDef_12 : Prop := numberFieldValuationRingHomDef_3 fun K _ F _ _ g v => ∃ T : Fin g → F, AuxNs146 K T ∧
  AuxNs4021 (v.comap (algebraMap K F)) v T ∧ ∀ y, auxDef_173 v (adjoin K (Set.range T)).toSubfield y

def subalgebraDef_27 : Prop := numberFieldValuationRingHomDef_3 fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, IsSmoothPlaceInternal K O ∧
  ∀ y ∈ O, v y ≤ 1

def AuxNs1781 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation aux_sym_7787 ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', aux_sym_198 L φ x = aux_sym_198 L φ' x' → aux_sym_42 φ x χ D = aux_sym_42 φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → RegularOnInternal L O (aux_sym_198 L φ x) →
      w (aux_sym_42 φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation aux_sym_7787 ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (aux_sym_42 φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (aux_sym_42 φ x χ (E ∘ I))

def ringHomAlgHomComplexDef_25 : Prop := ∀ [Algebra aux_sym_7787 ℂ], numberFieldRingHomDef_7 fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap aux_sym_7787 ℂ).comp a → ∃ b : F →ₐ[aux_sym_7787] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin aux_sym_7787 (Set.range χ)

def AuxNs123 : Prop := intermediateFieldNumberFieldDef_2 fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F)
  (ψ : A.auxDef_212 →+* F), AuxNs3603 (algebraMap K aux_sym_7787) ψ ∧ AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra aux_sym_7787 ℂ], intermediateFieldDerivationComplexDef_2 A m.coeff fun j => m.coord j

def numberFieldDerivationRingHomDef : Prop := ∀ [Algebra aux_sym_7787 ℂ] (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (g : ℕ) φ
  (x : Fin g → A.auxDef_212) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.aux_decl_252 (aux_sym_363 K)) (χ : Option R → A.auxDef_212 →+* ℂ), AuxNs146 K x → intermediateFieldDerivationComplexDef_2 A φ x →
  AlgebraicIndependent aux_sym_7787 (Function.uncurry t) → (∀ r, auxDef_6025 (P r) (χ r) ∧ ∀ y, auxDef_11208 (t r) (χ r y)) →
    ∃ ζ, auxDef_6025 (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation aux_sym_7787 ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      aux_sym_42 φ x ζ D = aux_sym_42 φ x (χ none) D ∨ aux_sym_42 φ x ζ D = -aux_sym_42 φ x (χ none) D

def numberFieldComplexDef_6 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (L : aux_decl_563) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → aux_sym_7787), RingHomAlgHomComplexStruct L (discr L).natAbs θ θ'

def numberFieldMvpolyComplexDef : Prop := ∀ [Algebra aux_sym_7787 ℂ] (L : aux_decl_563) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) aux_sym_7787) (Φ : ι → _), n ≠ 0 → (∀ i, aux_decl_540 L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : aux_decl_563) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → aux_sym_7787), L ≤ L' ∧
      (∀ i α, ((Φ i).map (aux_sym_636 u₀)).IsRoot α → α ∈ L') ∧
      RingHomAlgHomComplexStruct L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def AuxNs4443 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (L : aux_decl_563) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → aux_sym_7787) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), RingHomAlgHomComplexStruct L m θ θ' → AlgebraicIndependent aux_sym_7787 T →
  (∀ r r', AuxNs5938 ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent aux_sym_7787 fun a : R × I => ∑ j, τ a.1 (algebraMap aux_sym_7787 ℂ (θ j)) * T (a.2, j)

def mvpolyRingHomSubfieldDef : Prop := ∀ [Algebra aux_sym_7787 ℂ] (L L' : aux_decl_563) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → aux_sym_7787) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), aux_decl_540 L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (aux_sym_636 u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → valuationMvpolyComplexDef s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, aux_sym_363 L' c ∈ N) →
      AuxNs5938 τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def numberFieldComplexDef_3 (P : ∀ [Algebra aux_sym_7787 ℂ] (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (L : aux_decl_563) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), aux_sym_280 A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra aux_sym_7787 ℂ] (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (L : aux_decl_563) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : aux_sym_280 A L W ι G δ n), P K A L W ι G δ n 𝒞

def subfieldComplexDef_6 : Prop := numberFieldComplexDef_3 fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, aux_sym_363 L c ∈ B) → (∀ b χ, auxDef_6025 (𝒞.down b) χ → aux_sym_309 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, auxDef_6025 a χ → (∀ y, χ y ∈ B) → aux_sym_309 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, aux_sym_309 𝒞.p B b → aux_sym_309 𝒞.p B c → aux_sym_309 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent aux_sym_7787 u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ aux_decl_202 𝒞.p 𝒞.f b = u ∧ auxDef_6025 (𝒞.down b) χ

def complexOptionDef_2 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), auxDef_230 p G →
  ∀ z : Option (Fin G) → adjoin aux_sym_7787 (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent aux_sym_7787 z

def intermediateFieldValuationAlgHomDef_3 : Prop := ∀ [Algebra aux_sym_7787 ℂ], valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField aux_sym_7787 ℂ) (w : Valuation ℂ ℝ≥0), ValuationNnrealStruct s v T → Countable B →
  (∀ c, w (algebraMap aux_sym_7787 ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[aux_sym_7787] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def valuationDerivationComplexDef : Prop := ∀ [Algebra aux_sym_7787 ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation aux_sym_7787 ℂ ℂ), complexSumDef_61 p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def numberFieldRingHomAlgHomDef_4 (P : ∀ [Algebra aux_sym_7787 ℂ] (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (L : aux_decl_563) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), aux_sym_280 A L W ι G δ n → A.auxDef_212 →
      (Fin g → A.auxDef_212) → aux_sym_3292 → ℝ≥0∞ → Prop) : Prop := numberFieldComplexDef_3 fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.auxDef_212) (F : Type) [Field F] [Algebra aux_sym_7787 F] (ψ : A.auxDef_212 →+* F) s,
    AuxNs3603 (algebraMap K aux_sym_7787) ψ → AuxNs146 K x → intermediateFieldDerivationComplexDef_2 A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (valuationEnnrealNnrealDef s (ψ φ) (ψ ∘ x))

def AuxNs332 : Prop := numberFieldRingHomAlgHomDef_4 fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation aux_sym_7787 ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent aux_sym_7787 (aux_decl_202 𝒞.p 𝒞.f b) →
  auxDef_6025 (𝒞.down b) χ → (∀ c, w (algebraMap aux_sym_7787 ℂ c) = s.v c) →
  (∀ y, auxDef_11208 (aux_decl_202 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (aux_sym_177 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (aux_decl_202 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (aux_sym_42 φ x χ (E ∘ I)) : ℝ≥0)

def AuxNs279 : Prop := numberFieldRingHomAlgHomDef_4 fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ smoothMultipliers_2 K (𝓞 K) (aux_sym_198 K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def ringHomAlgHomCoeffDef_3 : Prop := intermediateFieldNumberFieldDef_2 fun K _ A m => A.dim = 0 → ∃ ψ : A.auxDef_212 →+* aux_sym_7787,
  AuxNs3603 (algebraMap K aux_sym_7787) ψ ∧ AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ AuxNs377 (algebraMap K aux_sym_7787)
    (smoothMultipliers_2 K (𝓞 K) (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) (ψ m.coeff) fun j => ψ (m.coord j)

def logCoeffDef : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K),
    ∀ s : aux_sym_3292, s.v (n * a c) * valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → auxDef_326 m H →
      H + Real.log n ≤ H' → auxDef_3860 m (smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K)) H'

def auxDef_1886 : Prop := ∀ c, auxDef_868 c → auxDef_1150 fun g d => g * ((c g d + 7) * c g d)

structure AuxStruct341 : Prop extends AuxStruct299 where
  aux_sym_6231 : AuxNs4365
  aux_sym_8998 : AuxNs4295
  aux_sym_7636 : algHomDef_23
  aux_sym_2087 : aux_decl_999
  between : AuxNs384
  aux_sym_6201 : numberFieldRingHomAlgHomDef_15
  aux_sym_1397 : AuxNs440
  aux_sym_10266 : AuxNs4218
  aux_sym_4346 : AuxNs5103
  aux_sym_683 : AuxNs4709
  aux_sym_6453 : aux_decl_789
  aux_sym_11008 : ∃ R C, intermediateFieldNumberFieldMatrixDef R C

structure AuxNs5867 : Prop where
  aux_sym_4483 : auxDef_3283
  fld_2290 : AuxStruct341 → valuationRingHomComplexDef
  fld_1638 : AuxStruct341 → valuationRingHomComplexDef → algHomComplexDef_22
  aux_sym_1170 : AuxNs4363
  exchange : AuxNs5180
  decomposition : AuxNs277
  inertia : AuxNs277 → algHomDef_12
  aux_sym_1321 : auxDef_3283 → algHomDef_12 → valuationRingHomSubfieldDef
  fld_1048 : AuxStruct341 → algHomComplexDef_22 → derivationComplexNnrealDef
  fld_1907 : AuxStruct341 → algHomComplexDef_22 → algHomComapDef_8
  fld_1391 : AuxStruct341 → algHomComplexDef_22 → algHomComapDef_8 → algHomComapDef_12
  fld_263 : AuxStruct341 → algHomComplexDef_22 → algHomComapDef_8 → algHomComapDef_12 → subalgebraDef_27
  aux_sym_2805 : AuxNs1781
  aux_sym_10946 : AuxStruct341 → ringHomAlgHomComplexDef_25
  invariant : AuxStruct341 → AuxNs4363 → AuxNs1781 → ringHomAlgHomComplexDef_25 → AuxNs123
  fld_2821 : AuxStruct341 → AuxNs4363 → AuxNs5180 → numberFieldDerivationRingHomDef
  fld_1234 : numberFieldComplexDef_6
  fld_466 : numberFieldComplexDef_6 → numberFieldMvpolyComplexDef
  fld_1272 : AuxNs4443
  fld_2256 : algHomComplexDef_22 → mvpolyRingHomSubfieldDef
  fld_2090 : AuxStruct341 → auxDef_3283 → subfieldComplexDef_6
  fld_1427 : complexOptionDef_2
  aux_sym_10398 : AuxStruct341 → valuationRingHomComplexDef → intermediateFieldValuationAlgHomDef_3
  fld_2438 : valuationDerivationComplexDef
  tangent : AuxStruct341 → AuxNs4363 → AuxNs5180 → AuxNs1781 → subfieldComplexDef_6 → complexOptionDef_2 → intermediateFieldValuationAlgHomDef_3 → valuationDerivationComplexDef →
    AuxNs332
  aux_sym_7831 : AuxStruct341 → algHomComplexDef_22 → AuxNs4363 → valuationRingHomSubfieldDef → derivationComplexNnrealDef → subalgebraDef_27 → AuxNs1781 → numberFieldDerivationRingHomDef →
    numberFieldMvpolyComplexDef → AuxNs4443 → mvpolyRingHomSubfieldDef → subfieldComplexDef_6 → AuxNs332 → AuxNs279
  aux_sym_5676 : AuxStruct341 → algHomComplexDef_22 → subalgebraDef_27 → ringHomAlgHomCoeffDef_3
  aux_sym_5225 : AuxStruct341 → logCoeffDef
  fld_1369 : AuxStruct341 → AuxNs123 → AuxNs279 → ringHomAlgHomCoeffDef_3 → logCoeffDef → auxDef_1886

theorem AuxNs5867.aux_sym_3679 (S : AuxNs5867) (k : AuxStruct341) : auxDef_1886 :=
  have extend : valuationRingHomComplexDef := S.fld_2290 k
  have aux_sym_3533 : algHomComplexDef_22 := S.fld_1638 k extend
  have basis : algHomComapDef_8 := S.fld_1907 k aux_sym_3533
  have smooth : subalgebraDef_27 := S.fld_263 k aux_sym_3533 basis (S.fld_1391 k aux_sym_3533 basis)
  have fields : subfieldComplexDef_6 := S.fld_2090 k S.aux_sym_4483
  S.fld_1369 k (S.invariant k S.aux_sym_1170 S.aux_sym_2805 (S.aux_sym_10946 k))
    (S.aux_sym_7831 k aux_sym_3533 S.aux_sym_1170 (S.aux_sym_1321 S.aux_sym_4483 (S.inertia S.decomposition))
      (S.fld_1048 k aux_sym_3533) smooth S.aux_sym_2805 (S.fld_2821 k S.aux_sym_1170 S.exchange)
      (S.fld_466 S.fld_1234) S.fld_1272 (S.fld_2256 aux_sym_3533) fields
      (S.tangent k S.aux_sym_1170 S.exchange S.aux_sym_2805 fields S.fld_1427 (S.aux_sym_10398 k extend) S.fld_2438))
    (S.aux_sym_5676 k aux_sym_3533 smooth) (S.aux_sym_5225 k)

end aux_sym_5167.aux_sym_6953.AuxNs108
