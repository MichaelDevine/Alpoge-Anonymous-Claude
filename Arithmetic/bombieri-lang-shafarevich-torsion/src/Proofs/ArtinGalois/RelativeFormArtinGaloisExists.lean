module
public import Proofs.ArtinGalois.RelativeFormGround

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Neron Dual CoreArithmeticNs2408 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def IsArtinGaloisExistsPred110 : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def ArtinGaloisStruct112 : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def IsArtinGaloisExistsPred558 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (s : ArtinGaloisDefsNs6) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), IsMvpolyPolySuppEqPred s w T) ∧
  ∀ (w : _) (T : J → ℂ), IsMvpolyPolySuppEqPred s w T → AlgebraicIndependent ArtinGaloisStruct462 T ∧ (∀ c, w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, IsMvpolyPolyExistsPred264 T y → ∃ c, w y = s.v c

def PolynomialRingsNs1502 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField ArtinGaloisStruct462 ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation ArtinGaloisStruct462 ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation ArtinGaloisStruct462 ℂ ℂ) y,
  IsMvpolyPolyExistsPred264 t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField ArtinGaloisStruct462 ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def WittSubspaceNs896 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField ArtinGaloisStruct462 ℂ), AlgebraicIndependent ArtinGaloisStruct462 (Sum.elim u t) →
  ((∀ y ∈ B, IsMvpolyPolyExistsPred264 u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent ArtinGaloisStruct462 x →
    (∀ j, IsMvpolyPolyExistsPred264 t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent ArtinGaloisStruct462 z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def IsDerivCoeffExistsPred {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def GaloisStruct10 (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def ArtinGaloisNs58 : Prop := GaloisStruct10 fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def IsArtinGaloisLePred4 : Prop := GaloisStruct10 fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → IsDerivCoeffExistsPred w (algebraMap E N).fieldRange y

def IsArtinGaloisIffPred14 : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ IsDerivCoeffExistsPred w E y

def IsArtinGaloisPropPred14 (P : ∀ [Algebra ArtinGaloisStruct462 ℂ] (K : Ground) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (K : Ground) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), IsMvpolyPolySuppEqPred s w T → E = Subfield.closure (Set.range (ArtinGaloisStruct12 K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ IsDerivCoeffExistsPred w E y) → P K J w T M

def IsArtinGaloisLePred12 : Prop := IsArtinGaloisPropPred14 fun _ _ _ w T M => ∀ (D : Derivation ArtinGaloisStruct462 ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def IsArtinGaloisPropPred50 (P : ∀ (K : Ground) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := IsArtinGaloisPropPred14 fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), LinearRecurrenceNs4 K x → ζ.comp (algebraMap K F) = ArtinGaloisStruct12 K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def IsArtinGaloisExistsPred270 : Prop := IsArtinGaloisPropPred50 fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, LinearRecurrenceNs4 K T ∧ ArtinGaloisNs1820 (v.comap (algebraMap K F)) v T

def IsArtinGaloisExistsPred414 : Prop := IsArtinGaloisPropPred50 fun K _ F _ _ g v => ∃ T : Fin g → F, LinearRecurrenceNs4 K T ∧
  ArtinGaloisNs1820 (v.comap (algebraMap K F)) v T ∧ ∀ y, IsDerivCoeffExistsPred v (adjoin K (Set.range T)).toSubfield y

def IsArtinGaloisExistsPred452 : Prop := IsArtinGaloisPropPred50 fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, IsSmoothPlace K O ∧
  ∀ y ∈ O, v y ≤ 1

def SchemesCurvesNs258 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation ArtinGaloisStruct462 ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', sum_eq_lem_32 L φ x = sum_eq_lem_32 L φ' x' → value_2 φ x χ D = value_2 φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → RegularOn L O (sum_eq_lem_32 L φ x) →
      w (value_2 φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation ArtinGaloisStruct462 ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (value_2 φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (value_2 φ x χ (E ∘ I))

def IsArtinGaloisExistsPred560 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ], IsArtinGaloisPropPred34 fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap ArtinGaloisStruct462 ℂ).comp a → ∃ b : F →ₐ[ArtinGaloisStruct462] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin ArtinGaloisStruct462 (Set.range χ)

def ArtinGaloisNs10 : Prop := IsArtinGaloisPropPred24 fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F)
  (ψ : A.SchemesCurvesStruct8 →+* F), SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ ∧ CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra ArtinGaloisStruct462 ℂ], IsArtinGaloisExistsPred164 A m.coeff fun j => m.coord j

def IsSumExistsPred56 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (K : Ground) [NumberField K] (A : AbelianVariety K) (g : ℕ) φ
  (x : Fin g → A.SchemesCurvesStruct8) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.points_2 (ArtinGaloisStruct12 K)) (χ : Option R → A.SchemesCurvesStruct8 →+* ℂ), LinearRecurrenceNs4 K x → IsArtinGaloisExistsPred164 A φ x →
  AlgebraicIndependent ArtinGaloisStruct462 (Function.uncurry t) → (∀ r, IsArtinGaloisPropPred76 (P r) (χ r) ∧ ∀ y, IsMvpolyPolyExistsPred264 (t r) (χ r y)) →
    ∃ ζ, IsArtinGaloisPropPred76 (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation ArtinGaloisStruct462 ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      value_2 φ x ζ D = value_2 φ x (χ none) D ∨ value_2 φ x ζ D = -value_2 φ x (χ none) D

def IsDiscrExistsPred : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (L : Ground) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → ArtinGaloisStruct462), SumStruct144 L (discr L).natAbs θ θ'

def IsMvpolyPolyDiscrExistsPred12 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (L : Ground) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) ArtinGaloisStruct462) (Φ : ι → _), n ≠ 0 → (∀ i, MvpolyPolyStruct58 L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : Ground) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → ArtinGaloisStruct462), L ≤ L' ∧
      (∀ i α, ((Φ i).map (abelianHeightsDef_36 u₀)).IsRoot α → α ∈ L') ∧
      SumStruct144 L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def ArtinGaloisNs2066 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (L : Ground) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → ArtinGaloisStruct462) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), SumStruct144 L m θ θ' → AlgebraicIndependent ArtinGaloisStruct462 T →
  (∀ r r', ConvexMeasureFixedNs ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent ArtinGaloisStruct462 fun a : R × I => ∑ j, τ a.1 (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * T (a.2, j)

def IsMvpolyPolySumNeZeroPred2 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (L L' : Ground) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → ArtinGaloisStruct462) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), MvpolyPolyStruct58 L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (abelianHeightsDef_36 u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → IsMvpolyPolySuppEqPred s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, ArtinGaloisStruct12 L' c ∈ N) →
      ConvexMeasureFixedNs τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def IsArtinGaloisPropPred80 (P : ∀ [Algebra ArtinGaloisStruct462 ℂ] (K : Ground) [NumberField K] (A : AbelianVariety K) (L : Ground) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), CombinatoricsGraphNs30 A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra ArtinGaloisStruct462 ℂ] (K : Ground) [NumberField K] (A : AbelianVariety K) (L : Ground) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : CombinatoricsGraphNs30 A L W ι G δ n), P K A L W ι G δ n 𝒞

def IsArtinGaloisExistsPred318 : Prop := IsArtinGaloisPropPred80 fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, ArtinGaloisStruct12 L c ∈ B) → (∀ b χ, IsArtinGaloisPropPred76 (𝒞.down b) χ → WittSubspaceNs60 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, IsArtinGaloisPropPred76 a χ → (∀ y, χ y ∈ B) → WittSubspaceNs60 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, WittSubspaceNs60 𝒞.p B b → WittSubspaceNs60 𝒞.p B c → WittSubspaceNs60 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent ArtinGaloisStruct462 u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b = u ∧ IsArtinGaloisPropPred76 (𝒞.down b) χ

def IsArtinGaloisEqPred1042 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), WittSubspaceStruct6 p G →
  ∀ z : Option (Fin G) → adjoin ArtinGaloisStruct462 (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent ArtinGaloisStruct462 z

def IsArtinGaloisExistsPred534 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ], ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField ArtinGaloisStruct462 ℂ) (w : Valuation ℂ ℝ≥0), ArtinGaloisStruct134 s v T → Countable B →
  (∀ c, w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[ArtinGaloisStruct462] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def IsArtinGaloisNeZeroPred26 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation ArtinGaloisStruct462 ℂ ℂ), IsSumExistsPred120 p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def IsArtinGaloisPropPred16 (P : ∀ [Algebra ArtinGaloisStruct462 ℂ] (K : Ground) [NumberField K] (A : AbelianVariety K) (L : Ground) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), CombinatoricsGraphNs30 A L W ι G δ n → A.SchemesCurvesStruct8 →
      (Fin g → A.SchemesCurvesStruct8) → ArtinGaloisDefsNs6 → ℝ≥0∞ → Prop) : Prop := IsArtinGaloisPropPred80 fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.SchemesCurvesStruct8) (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (ψ : A.SchemesCurvesStruct8 →+* F) s,
    SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ → LinearRecurrenceNs4 K x → IsArtinGaloisExistsPred164 A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (artinGaloisDef_1520 s (ψ φ) (ψ ∘ x))

def Tangent2 : Prop := IsArtinGaloisPropPred16 fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation ArtinGaloisStruct462 ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent ArtinGaloisStruct462 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b) →
  IsArtinGaloisPropPred76 (𝒞.down b) χ → (∀ c, w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c) →
  (∀ y, IsMvpolyPolyExistsPred264 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (value_2 φ x χ (E ∘ I)) : ℝ≥0)

def PolynomialRingsNs70 : Prop := IsArtinGaloisPropPred16 fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ smoothMultipliers K (𝓞 K) (sum_eq_lem_32 K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def IsCoeffExistsPred36 : Prop := IsArtinGaloisPropPred24 fun K _ A m => A.dim = 0 → ∃ ψ : A.SchemesCurvesStruct8 →+* ArtinGaloisStruct462,
  SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ ∧ CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ CoreArithmeticNs190 (algebraMap K ArtinGaloisStruct462)
    (smoothMultipliers K (𝓞 K) (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) (ψ m.coeff) fun j => ψ (m.coord j)

def IsLogCoeffNeZeroPred : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L K),
    ∀ s : ArtinGaloisDefsNs6, s.v (n * a c) * artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → IsAbelianHeightsEqPred10 m H →
      H + Real.log n ≤ H' → IsSchemesCurvesPropPred32 m (smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L K)) H'

def IsArtinGaloisEqPred266 : Prop := ∀ c, IsTensorLiouvilleExistsPred c → IsArtinGaloisEqPred140 fun g d => g * ((c g d + 7) * c g d)

structure CoreArithmeticStruct526 : Prop extends ConvexMeasureNs1966 where
  core_arithmetic_eq_lem_14234 : ArtinGaloisNs2030
  core_arithmetic_eq_lem_20940 : ConvexMeasurePiNs
  core_arithmetic_eq_lem_17700 : ArtinGaloisStruct34
  core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500
  between : ArtinGaloisNs76
  core_arithmetic_eq_lem_14186 : IsArtinGaloisLtPred42
  core_arithmetic_eq_lem_2864 : PolynomialRingsNs112
  core_arithmetic_eq_lem_23992 : CoreArithmeticNs2468
  core_arithmetic_eq_lem_9824 : AbelianHeightsNs438
  core_arithmetic_eq_lem_972 : SchemesCurvesNs658
  core_arithmetic_eq_lem_14846 : IsFinrankEqPred22
  core_arithmetic_eq_lem_25788 : ∃ R C, IsPrimeSpectrumMatrixSumExistsPred R C

structure WittSubspaceNs1034 : Prop where
  core_arithmetic_eq_lem_10118 : IsArtinGaloisExistsPred110
  val_fld_5216 : CoreArithmeticStruct526 → ArtinGaloisStruct112
  val_fld_3688 : CoreArithmeticStruct526 → ArtinGaloisStruct112 → IsArtinGaloisExistsPred558
  val_fld_500 : PolynomialRingsNs1502
  exchange : WittSubspaceNs896
  decomposition : ArtinGaloisNs58
  inertia : ArtinGaloisNs58 → IsArtinGaloisLePred4
  primeSpectrumDef_12 : IsArtinGaloisExistsPred110 → IsArtinGaloisLePred4 → IsArtinGaloisIffPred14
  val_fld_2354 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisLePred12
  val_fld_4320 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred270
  val_fld_3114 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred270 → IsArtinGaloisExistsPred414
  val_fld_566 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred270 → IsArtinGaloisExistsPred414 → IsArtinGaloisExistsPred452
  core_arithmetic_eq_lem_6184 : SchemesCurvesNs258
  mvpolyPolyAbsDef_88 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred560
  invariant : CoreArithmeticStruct526 → PolynomialRingsNs1502 → SchemesCurvesNs258 → IsArtinGaloisExistsPred560 → ArtinGaloisNs10
  val_fld_6366 : CoreArithmeticStruct526 → PolynomialRingsNs1502 → WittSubspaceNs896 → IsSumExistsPred56
  val_fld_2758 : IsDiscrExistsPred
  val_fld_1020 : IsDiscrExistsPred → IsMvpolyPolyDiscrExistsPred12
  val_fld_2858 : ArtinGaloisNs2066
  val_fld_5130 : IsArtinGaloisExistsPred558 → IsMvpolyPolySumNeZeroPred2
  val_fld_4768 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred110 → IsArtinGaloisExistsPred318
  val_fld_3198 : IsArtinGaloisEqPred1042
  wittDef_108 : CoreArithmeticStruct526 → ArtinGaloisStruct112 → IsArtinGaloisExistsPred534
  val_fld_5546 : IsArtinGaloisNeZeroPred26
  tangent : CoreArithmeticStruct526 → PolynomialRingsNs1502 → WittSubspaceNs896 → SchemesCurvesNs258 → IsArtinGaloisExistsPred318 → IsArtinGaloisEqPred1042 → IsArtinGaloisExistsPred534 → IsArtinGaloisNeZeroPred26 →
    Tangent2
  core_arithmetic_eq_lem_18102 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → PolynomialRingsNs1502 → IsArtinGaloisIffPred14 → IsArtinGaloisLePred12 → IsArtinGaloisExistsPred452 → SchemesCurvesNs258 → IsSumExistsPred56 →
    IsMvpolyPolyDiscrExistsPred12 → ArtinGaloisNs2066 → IsMvpolyPolySumNeZeroPred2 → IsArtinGaloisExistsPred318 → Tangent2 → PolynomialRingsNs70
  coreArithmeticDef_1506 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred452 → IsCoeffExistsPred36
  finrankLogDef_6 : CoreArithmeticStruct526 → IsLogCoeffNeZeroPred
  val_fld_3062 : CoreArithmeticStruct526 → ArtinGaloisNs10 → PolynomialRingsNs70 → IsCoeffExistsPred36 → IsLogCoeffNeZeroPred → IsArtinGaloisEqPred266

theorem WittSubspaceNs1034.sum_ne_zero_of_abs_lem (S : WittSubspaceNs1034) (k : CoreArithmeticStruct526) : IsArtinGaloisEqPred266 :=
  have extend : ArtinGaloisStruct112 := S.val_fld_5216 k
  have matrix_linear_dvd_of_ideal_prime_lem : IsArtinGaloisExistsPred558 := S.val_fld_3688 k extend
  have basis : IsArtinGaloisExistsPred270 := S.val_fld_4320 k matrix_linear_dvd_of_ideal_prime_lem
  have smooth : IsArtinGaloisExistsPred452 := S.val_fld_566 k matrix_linear_dvd_of_ideal_prime_lem basis (S.val_fld_3114 k matrix_linear_dvd_of_ideal_prime_lem basis)
  have fields : IsArtinGaloisExistsPred318 := S.val_fld_4768 k S.core_arithmetic_eq_lem_10118
  S.val_fld_3062 k (S.invariant k S.val_fld_500 S.core_arithmetic_eq_lem_6184 (S.mvpolyPolyAbsDef_88 k))
    (S.core_arithmetic_eq_lem_18102 k matrix_linear_dvd_of_ideal_prime_lem S.val_fld_500 (S.primeSpectrumDef_12 S.core_arithmetic_eq_lem_10118 (S.inertia S.decomposition))
      (S.val_fld_2354 k matrix_linear_dvd_of_ideal_prime_lem) smooth S.core_arithmetic_eq_lem_6184 (S.val_fld_6366 k S.val_fld_500 S.exchange)
      (S.val_fld_1020 S.val_fld_2758) S.val_fld_2858 (S.val_fld_5130 matrix_linear_dvd_of_ideal_prime_lem) fields
      (S.tangent k S.val_fld_500 S.exchange S.core_arithmetic_eq_lem_6184 fields S.val_fld_3198 (S.wittDef_108 k extend) S.val_fld_5546))
    (S.coreArithmeticDef_1506 k matrix_linear_dvd_of_ideal_prime_lem smooth) (S.finrankLogDef_6 k)

end Arithmetic2.AbelianHeights.RelativeForm
