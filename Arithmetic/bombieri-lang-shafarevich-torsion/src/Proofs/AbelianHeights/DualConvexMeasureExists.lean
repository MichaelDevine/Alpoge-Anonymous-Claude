module
public import Proofs.ArtinGalois.DualCoeffEqPred6
public import Proofs.ArtinGalois.DualArtinGaloisPred154
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height Neron Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def convex_measure_exists_lem_240 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def MatrixLinearNs2484 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = convex_measure_exists_lem_240 τ fun j => M * n j

def derivDef_2 (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def TorusFourierNs6 (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = convex_measure_exists_lem_240 τ q ∧ ∀ l, convex_measure_exists_lem_240 τ l ∈ Λ → ∃ n : ℤ, derivDef_2 l q = n

abbrev CoreArithmeticNs172 (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def PolynomialRingsRepresentsNs (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (CoreArithmeticNs172 g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = convex_measure_exists_lem_240 τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra ArtinGaloisStruct462 ℂ]

def SchemesCurvesNs270 (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := Siegel τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, IsAbelianHeightsExistsPred10 (algebraMap ArtinGaloisStruct462 ℂ) (matrixDef_362 M τ (convex_measure_exists_lem_240 τ q)) y

def ConvexMeasureNs1152 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (matrixDef_362 M τ z c)) = κ • matrixDef_362 M τ w

variable {E : Type} [Field E] [Algebra ArtinGaloisStruct462 E]

def IsMvpolyPolyMatrixIffPred (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : CoreArithmeticNs3768 g M → E) : Prop :=
  IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x) = ⊤ ∧ x (IsMatrixLinearLtPred38 hM) = 1 ∧
    ∀ (P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ mvpolyPolyIdealDef_176 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 ℂ) τ M)

def CombinatoricsGraphAnalyticNs (τ : Matrix (Fin g) (Fin g) ℂ) (x : CoreArithmeticNs3768 g M → E) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ) : Prop :=
  IsAbelianHeightsExistsPred10 (ev : E →+* ℂ) (matrixDef_362 M τ z) x

structure MatrixStruct84 (τ : Matrix (Fin g) (Fin g) ℂ) (x : CoreArithmeticNs3768 g M → E) (Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, CombinatoricsGraphAnalyticNs τ x z ev →
    CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : PolynomialRingsRepresentsNs τ M (MatrixLinearNs2484 τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, derivDef_2 (fun j => l j) (fun j => n j / M) = k

structure CombinatoricsGraphNs134 {K : Type} [Field K] (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.points_2 ((algebraMap ArtinGaloisStruct462 ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → MatrixLinearNs2484 τ 1 z
  high : ∀ z, MatrixLinearNs2484 τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  core_arithmetic_exists_lem_1016 : ∀ (σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ) h z, ∃ w, A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h (u z) = u w ∧ ConvexMeasureNs1152 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def IsMatrixPropPred8 (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, MatrixLinearNs2484 W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ TorusFourierNs6 τ Λ (z (true, j))

omit [Algebra ArtinGaloisStruct462 ℂ]

def IsLogHeightFinrankExistsPred6 (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : CoreArithmeticNs3768 g R → L), IsAbelianHeightsExistsPred10 i (matrixDef_668 R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def IsMatrixMatrixLtPred (P : ∀ [Algebra ArtinGaloisStruct462 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra ArtinGaloisStruct462 ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → SchemesCurvesNs270 τ → P g M hM τ

def IsMatrixPropPred24 (P : ∀ [Algebra ArtinGaloisStruct462 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra ArtinGaloisStruct462 E], (CoreArithmeticNs3768 g M → E) → Prop) : Prop := IsMatrixMatrixLtPred fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra ArtinGaloisStruct462 E] (x : CoreArithmeticNs3768 g M → E), IsMvpolyPolyMatrixIffPred τ hM x → P g M hM τ E x

def ArtinGaloisNs2844 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (E : Type) [Field E] [Algebra ArtinGaloisStruct462 E] [Countable E]
  (i : E →ₐ[ArtinGaloisStruct462] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[ArtinGaloisStruct462] ℂ, ∃ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, ∀ y, σ (i y) = i' y

def CoreArithmeticNs3110 : Prop := IsMatrixMatrixLtPred fun _ M _ τ => (∀ z, matrixDef_362 M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, matrixDef_362 M τ z = κ • matrixDef_362 M τ w) ↔ MatrixLinearNs2484 τ M (z - w)) ∧
  (∀ σ z, ∃ w, ConvexMeasureNs1152 τ M σ z w) ∧ DenseRange (convex_measure_exists_lem_240 τ) ∧ Function.Injective (convex_measure_exists_lem_240 τ) ∧
  ∀ c, Differentiable ℂ (fun z => matrixDef_362 M τ z c) ∧ ∃ z, matrixDef_362 M τ z c ≠ 0

def CoreArithmeticNs2250 : Prop := IsMatrixMatrixLtPred fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → SchemesCurvesNs270 τ' →
  (∀ z, (∀ j, MatrixLinearNs2484 τ M (z j)) → MatrixLinearNs2484 τ' M' (T z)) →
    ∀ σ z w, (∀ j, ConvexMeasureNs1152 τ M σ (z j) (w j)) → ConvexMeasureNs1152 τ' M' σ (T z) (T w)

def ArtinGaloisNs1286 : Prop := IsMatrixMatrixLtPred fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra ArtinGaloisStruct462 E) (x : CoreArithmeticNs3768 g M → E), IsMvpolyPolyMatrixIffPred τ hM x

def ArtinGaloisNs1996 : Prop := IsMatrixPropPred24 fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[ArtinGaloisStruct462] ℂ, (∀ j, CombinatoricsGraphAnalyticNs τ x (z j) (ev j)) ∧
    PolynomialRingsNs88 (E := fun _ => E) ev

def SchemesCurvesNs258 : Prop := IsMatrixPropPred24 fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
  (∀ matrix_linear_ne_zero_of_mvpoly_poly_lem_16, CombinatoricsGraphAnalyticNs τ x z matrix_linear_ne_zero_of_mvpoly_poly_lem_16 → matrix_linear_ne_zero_of_mvpoly_poly_lem_16 = ev) ∧
  (∀ σ w, ConvexMeasureNs1152 τ M σ z w ↔ CombinatoricsGraphAnalyticNs τ x w ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp ev)) ∧
  (∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, ConvexMeasureNs1152 τ M σ z z → σ a = a

def IsAbelianHeightsExistsPred132 : Prop := IsMatrixPropPred24 fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[ArtinGaloisStruct462] E,
  ∀ z ev, CombinatoricsGraphAnalyticNs τ x z ev → CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t : E →ₐ[ArtinGaloisStruct462] E))

def abelianHeightsDef_832 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : CoreArithmeticNs3768 g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def CoreArithmeticNs3964 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, matrixDef_362 M τ (z + convex_measure_exists_lem_240 τ fun j => n' j / M) (abelianHeightsDef_832 hM n) *
      matrixDef_362 M τ z (abelianHeightsDef_832 hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        matrixDef_362 M τ z (abelianHeightsDef_832 hM (n + n')) *
          matrixDef_362 M τ (z + convex_measure_exists_lem_240 τ fun j => n' j / M) (IsMatrixLinearLtPred38 hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = derivDef_2 (fun j => n j / M) (fun j => l j) + k

def CoreArithmeticFieldNs20 : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x =>
  ∃ Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M), MatrixStruct84 τ x Θ

def ArtinGaloisNs2766 : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x =>
  ∀ Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M), MatrixStruct84 τ x Θ → Θ.ArtinGaloisStruct6

def IsSurjNeZeroPred : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x =>
  ∀ Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M), MatrixStruct84 τ x Θ → ∃ ν : E →ₐ[ArtinGaloisStruct462] E, ∀ a y, Θ.t a (ν y) = ν y

def CoreArithmeticGroupNs : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x => ∀ (Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M)) Λ G z
  (ev : E →ₐ[ArtinGaloisStruct462] ℂ) (σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ) w, MatrixStruct84 τ x Θ → PolynomialRingsRepresentsNs τ M Λ G → CombinatoricsGraphAnalyticNs τ x z ev →
    ConvexMeasureNs1152 τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def CoreArithmeticNs2420 : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x => ∀ (Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M))
  (Λ : AddSubgroup (Fin g → ℂ)), MatrixStruct84 τ x Θ → (∀ z ∈ Λ, MatrixLinearNs2484 τ 1 z) → (∀ z, MatrixLinearNs2484 τ M z → z ∈ Λ) →
    ∃ G G', Θ.IsArtinGaloisIffPred54 G G' ∧ PolynomialRingsRepresentsNs τ M (· ∈ Λ) G ∧ PolynomialRingsRepresentsNs τ M (TorusFourierNs6 τ Λ) G'

def SchemesCurvesNs124 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.SchemesCurvesStruct8 ∧ ∀ P : A.points_2 i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.SchemesCurvesStruct8 →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.schemesCurvesDef_530 σ h P = P ↔ σ.comp ψ = ψ

def ArtinGaloisNs1066 : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra ArtinGaloisStruct462 F] (a : L →+* ArtinGaloisStruct462) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap ArtinGaloisStruct462 F).comp a → IntermediateField.adjoin ArtinGaloisStruct462 (Set.range ψ) = ⊤ → SchemesCurvesNs520 a ψ

def ArtinGaloisNs938 : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x => ∀ (Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M)) (K : Type)
  [Field K] [NumberField K] (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462) (m : ℕ) u G (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F]
  (j : F →ₐ[ArtinGaloisStruct462] E), MatrixStruct84 τ x Θ → CombinatoricsGraphNs134 A a τ m u → m ∣ M → PolynomialRingsRepresentsNs τ M (· ∈ u.ker) G →
    Θ.IsArtinGaloisIffPred44 G j → ∃ ψ : A.SchemesCurvesStruct8 →+* F, SchemesCurvesNs520 a ψ

def ArtinGaloisNs2906 : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x => ∀ (Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (CoreArithmeticNs172 g M)) (F : J → IntermediateField ArtinGaloisStruct462 E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra ArtinGaloisStruct462 Ψ] (x' : CoreArithmeticNs3768 g' R → Ψ), MatrixStruct84 τ x Θ → (∀ j, PolynomialRingsRepresentsNs τ M (Λ j) (G j)) →
  (∀ j, Θ.IsArtinGaloisIffPred44 (G j) (F j).val) → Even R → SchemesCurvesNs270 W → IsMvpolyPolyMatrixIffPred W hR x' →
  (∀ z, MatrixLinearNs2484 W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[ArtinGaloisStruct462] Ψ,
    PolynomialRingsNs88 (E := fun j => F j) i ∧ IntermediateField.adjoin ArtinGaloisStruct462 (⋃ j, Set.range (i j)) = ⊤

def PolynomialRingsNs572 : Prop := IsMatrixPropPred24 fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* ArtinGaloisStruct462) (y : CoreArithmeticNs3768 g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (ψ : mvpolyPolyDef_804 hM ρ →+* E),
    IsAbelianHeightsExistsPred10 ((algebraMap ArtinGaloisStruct462 ℂ).comp a) (matrixDef_668 M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    IsMatrixPropPred16 L ((algebraMap ArtinGaloisStruct462 ℂ).comp a) τ M ∧ IsMvpolyPolyPropPred40 L ((algebraMap ArtinGaloisStruct462 ℂ).comp a) τ M F ρ ∧
    SchemesCurvesNs520 a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (IsDiffMatrixMatrixEventuallyPred hM ρ c) = x c

def IsNormExistsPred48 {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  LinearRecurrenceNs φ₀ x₀ ∧ CombinatoricsGraphNs90 φ₀ x₀ ∧ ∀ φ x, (LinearRecurrenceNs φ x →
    ∃ c : ArtinGaloisStruct462, sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F c * φ₀) x₀) ∧ ∀ c : ArtinGaloisStruct462, LinearRecurrenceNs4 ArtinGaloisStruct462 x → φ ≠ 0 →
      sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F c * φ₀) x₀ →
        ∀ σ : ArtinGaloisStruct462 →+* ℂ, IsCoeffEqPred6 σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * IsCoeffEqPred6 σ φ₀ x₀

def PolynomialRingsNs1884 : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ IsMatrixPropPred24 fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), IsNormExistsPred48 φ₀ x₀

def AbelianHeightsStruct208 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] (a : E →ₐ[ArtinGaloisStruct462] F)
  (j : F →ₐ[ArtinGaloisStruct462] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), IsNormExistsPred48 φ₀ x₀ → IsNormExistsPred48 (a φ₀) (a ∘ x₀)

def ArtinGaloisNs1210 : Prop := IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  IsNormExistsPred48 φ₀ x₀ → ∃ m : AbelianHeightsNs168 L K g, m.Regular2 ∧ ∀ m' : AbelianHeightsNs168 L K g,
    m'.Regular2 ↔ ∃ a : L, m'.primeSpectrumCoeffDef L K = algebraMap L K a • m.primeSpectrumCoeffDef L K

def IsPrimeSpectrumMatrixSumExistsPred (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ArtinGaloisStruct462) [NumberField K] (A : AbelianVariety K),
    ∃ (_ : Algebra ArtinGaloisStruct462 ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      SchemesCurvesNs270 τ ∧ SchemesCurvesNs270 W ∧ CombinatoricsGraphNs134 A (algebraMap K ArtinGaloisStruct462) τ m u ∧ IsMatrixPropPred8 τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) → IsLogHeightFinrankExistsPred6 W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def ArtinGaloisNs34 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  SchemesCurvesNs270 τ → SchemesCurvesNs270 W → CombinatoricsGraphNs134 A a τ m u → IsMatrixPropPred8 τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra ArtinGaloisStruct462 F) (_ : Algebra ArtinGaloisStruct462 Ψ) (ψ : A.SchemesCurvesStruct8 →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : CoreArithmeticNs3768 (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : ArtinGaloisStruct462),
      SchemesCurvesNs520 a ψ ∧ IsNormExistsPred48 φ₀ x₀ ∧ IsMvpolyPolyMatrixIffPred W hR x' ∧ LinearRecurrenceNs φ₁ x₁ ∧ CombinatoricsGraphNs90 φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : ArtinGaloisDefsNs6, s.v c * artinGaloisDef_1520 s φ₁ x₁ ≤ artinGaloisDef_1520 s φ₀ x₀ ^ 8) ∧
      ∀ σ : ArtinGaloisStruct462 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * IsCoeffEqPred6 σ φ₁ x₁ ≤ IsCoeffEqPred6 σ φ₀ x₀ ^ 8

def ConvexMeasurePermNs : Prop := ∀ (K : IntermediateField ℚ ArtinGaloisStruct462) [NumberField K] (A : AbelianVariety K),
  (A.dim = 0 → A.IsMatrixExistsPred160 ∧ Function.Surjective (algebraMap K A.SchemesCurvesStruct8)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w

end Arithmetic2.AbelianHeights.Dual
