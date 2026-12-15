import Proofs.ArtinGalois.ParshinModelMatrixLinearNs622

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def ArtinGaloisStruct86 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → p L Ω t

def CoreArithmeticModelNs2 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : ArtinGaloisDefsNs6 L t, MatrixLinearNs622 b.1 V) ∧ ∀ b : ArtinGaloisDefsNs6 L t, MatrixLinearNs622 b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def IsMatrixLinearIffPred142 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def SchemesCurvesNs112 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : Place Ω F, (∀ f, f ∈ IsArtinGaloisIffPred48 x b ↔ x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1) ∧ MatrixLinearNs622 b (IsArtinGaloisIffPred48 x b) ∧ MatrixLinearNs622 b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ IsArtinGaloisIffPred48 x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ IsArtinGaloisIffPred16 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.suppSumProdDef 0 (M.red β.1 f)) ∧ MatrixLinearNs622 b (IsArtinGaloisIffPred16 M β) ∧
    (∀ a, a ∈ M.CoreArithmeticNs16 β ↔ ∀ V, MatrixLinearNs622 b V → (∀ a' ∈ M.CoreArithmeticNs16 β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ IsArtinGaloisIffPred16 M β ∧ M.ev (S.matrix_linear_eq_lem_3368 β) a = M.ev β a ∧ (a⁻¹ ∈ IsArtinGaloisIffPred16 M β → a⁻¹ ∈ M.CoreArithmeticNs16 β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.CoreArithmeticNs16 β)

def CoreArithmeticNs2600 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, MatrixLinearNs622 b V → ∃ β, ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V

def IsMatrixLinearIffPred58 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AbsStruct16 M G →
  (∀ x β, M.Over x β → log_height_le_lem_26 M G x = -x.nat_deg_exists_lem (G β)) ∧ (∀ β : S.CoreArithmeticNs3758, artinGaloisDef_404 M G β.1 β.2 = -M.idealIdealDef Ω β (G β) ∧
    artinGaloisDef_404 M G (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 = -M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (G β) ∧
    artinGaloisDef_732 M G β.1 = M.v β.1 (G β) ∧ artinGaloisDef_732 M G (S.matrix_linear_eq_lem_3368 β).1 = M.v (S.matrix_linear_eq_lem_3368 β).1 (G β)) ∧ (∀ i, artinGaloisDef_732 M G i ≠ 0) ∧
  (∀ φ, φ ∈ IsAbsMemPred10 M G ↔ φ ∈ matrixDef_200 Ω (log_height_le_lem_26 M G) ∧ artinGaloisDef_1494 M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, artinGaloisDef_1494 M G (c • φ) = b c * artinGaloisDef_1494 M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → AbelianHeightsNs22 b (artinGaloisDef_1494 M G) W

def IsAbsSumNeZeroPred4 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AbsStruct16 M G → (log_height_le_lem_26 M G).deg_ne_lem = ∑ i, artinGaloisDef_464 M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.idealIdealDef Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.idealIdealDef Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = artinGaloisDef_464 M G i) ∧
  ∀ φ ∈ IsAbsMemPred10 M G, ∀ i, M.v i φ = artinGaloisDef_732 M G i → 0 ≤ artinGaloisDef_464 M G i

def IsMatrixLinearNeZeroPred12 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → AbsStruct16 M (fun _ => f) ∧ log_height_le_lem_26 M (fun _ => f) = -core_arithmetic_eq_lem_300 Ω f ∧ ∀ i, artinGaloisDef_464 M (fun _ => f) i = 0) ∧
  ∀ G, AbsStruct16 M G → (∀ n : ℤ, AbsStruct16 M (G ^ n) ∧ log_height_le_lem_26 M (G ^ n) = n • log_height_le_lem_26 M G ∧
      ∀ i, artinGaloisDef_404 M (G ^ n) i = n • artinGaloisDef_404 M G i ∧ artinGaloisDef_464 M (G ^ n) i = n * artinGaloisDef_464 M G i ∧ artinGaloisDef_732 M (G ^ n) i = artinGaloisDef_732 M G i ^ n) ∧
    (∀ G', AbsStruct16 M G' → AbsStruct16 M (G * G') ∧ log_height_le_lem_26 M (G * G') = log_height_le_lem_26 M G + log_height_le_lem_26 M G' ∧
      ∀ i, artinGaloisDef_404 M (G * G') i = artinGaloisDef_404 M G i + artinGaloisDef_404 M G' i ∧ artinGaloisDef_464 M (G * G') i = artinGaloisDef_464 M G i + artinGaloisDef_464 M G' i ∧
        artinGaloisDef_732 M (G * G') i = artinGaloisDef_732 M G i * artinGaloisDef_732 M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.CoreArithmeticNs16 β ∧ G β / G' β ∈ M.CoreArithmeticNs16 β) → AbsStruct16 M G' ∧ log_height_le_lem_26 M G' = log_height_le_lem_26 M G ∧
      artinGaloisDef_404 M G' = artinGaloisDef_404 M G ∧ artinGaloisDef_732 M G' = artinGaloisDef_732 M G ∧ IsAbsMemPred10 M G' = IsAbsMemPred10 M G

def IsMatrixLinearExistsPred236 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M =>
  (AbsStruct16 M (M.gen X)⁻¹ ∧ log_height_le_lem_26 M (M.gen X)⁻¹ = X.K ∧
    ∀ i, artinGaloisDef_464 M (M.gen X)⁻¹ i = S.d i ∧ artinGaloisDef_732 M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : SchemesCurvesNs8 Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14) → ∃ G, AbsStruct16 M G ∧ log_height_le_lem_26 M G = E ∧ artinGaloisDef_404 M G = M.push E ∧
    (∀ i, artinGaloisDef_732 M G i = 1) ∧ ∀ β ∈ S.convexMeasureDef_14, G β = 1

def IsMatrixLinearEqZeroPred40 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.CoreArithmeticNs3758 → ℤ) (G : S.CoreArithmeticNs3758 → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.convexMeasureDef_14, matrixLinearDef_900 (b (s (S.matrix_linear_eq_lem_3368 β).1)) - matrixLinearDef_900 (b (s β.1)) = k β * M.mvpolyPolySuppDef β) →
  (∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) → AbsStruct16 M G ∧ log_height_le_lem_26 M G = 0 ∧
    ∀ i, artinGaloisDef_732 M G i = b (s i) ∧ artinGaloisDef_464 M G i = -∑ β ∈ S.convexMeasureDef_14 with β.1 = i, k β

def TensorLiouvilleNs4 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (w : S.CoreArithmeticNs3758 → ℚ) (e : S.ι → ℚ), S.ComplexAnalyticNs122 →
  (∀ β ∈ S.convexMeasureDef_14, 0 < w β ∧ w (S.matrix_linear_eq_lem_3368 β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.convexMeasureDef_14 with β.1 = i, w β * (h β.1 - h (S.matrix_linear_eq_lem_3368 β).1) = e i

def IsSumExistsPred64 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ AbsStruct16 M G ∧ log_height_le_lem_26 M G = 0 ∧ ∀ i, artinGaloisDef_464 M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), AbsStruct16 M G ∧ log_height_le_lem_26 M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + artinGaloisDef_464 M G i

def CoreArithmeticEvalNs : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, AbsStruct16 M G → ConvexMeasureConeNs24 M G T →
  matrixDef_200 Ω (X.K - log_height_le_lem_26 M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ IsArtinGaloisIffPred16 M β) →
    (∀ β ∈ S.convexMeasureDef_14, M.ev β (h β.1 / G β) = M.ev (S.matrix_linear_eq_lem_3368 β) (h (S.matrix_linear_eq_lem_3368 β).1 / G β)) →
      ∃ φ ∈ IsAbsMemPred10 M G, ∀ i, M.v i (φ - h i) < artinGaloisDef_732 M G i

def IsAbsExistsPred364 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, AbsStruct16 M G → ConvexMeasureConeNs24 M G T →
  ∀ h : S.CoreArithmeticNs3758 → F, (∀ β, (h (S.matrix_linear_eq_lem_3368 β) - h β) / G β ∈ M.CoreArithmeticNs16 β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ artinGaloisDef_732 M G i) → {x : Place Ω F | ¬x.suppSumProdDef 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.CoreArithmeticNs16 β

def ConvexMeasureNs280 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, SchemesCurvesNs8 L (S.K i)) (a : S.CoreArithmeticNs3758 → F),
  AbsStruct16 M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).deg_ne_lem < artinGaloisDef_464 M G i) →
  (∀ β, a β / G β ∈ M.CoreArithmeticNs16 β ∧ a (S.matrix_linear_eq_lem_3368 β) = a β) → ∃ φ ∈ IsAbsMemPred10 M G,
    ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef (n β.1 β.2 + S.matrixLinearDef_696 β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def IsMvpolyPolyIdealLtPred16 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AbsStruct16 M G → ∀ β,
  ((∀ i, S.d i + 1 < artinGaloisDef_464 M G i) → ∃ φ ∈ IsAbsMemPred10 M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < artinGaloisDef_464 M G i) → ∃ φ ∈ IsAbsMemPred10 M G, β.2.nat_deg_exists_lem (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.convexMeasureDef_14 → (S.matrix_linear_eq_lem_3368 β).2.suppSumProdDef 2 (M.red (S.matrix_linear_eq_lem_3368 β).1 (φ / G β))))

def MatrixLinearNs24 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ ψ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 ψ → 0 < integrable_integral_eq_of_tendsto_lem ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + matrixLinearDef_900 (b.1 a)

def IsMatrixLinearExistsPred288 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) ∧
  integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) = -1 ∧
  ∀ φ : ArtinGaloisDefsNs6 L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → ConvexMeasureNs18 (fun b => matrixLinearDef_900 (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def IsSubmoduleSumExistsPred6 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V), MatrixLinearLocalNs ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def CoreArithmeticNs48 : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V

def MatrixLinearStruct236 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (C : AbelianHeightsStateNs L F t) (Φ : Finset F),
  (∃ C' : AbelianHeightsStateNs L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : ArtinGaloisDefsNs6 L t) w z, ArtinGaloisNs1820 b.1 w z → ∃ N : CoreArithmeticNs172 L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.ConvexMeasureNs1152 γ b → ∀ f, w (C.ρ γ f) = w f

def IsLinIndepNePred : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ w, ArtinGaloisNs1820 b.1 w x → MatrixLinearNs1310 b.1 w e

def CoreArithmeticPointsNs : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (C : AbelianHeightsStateNs L F t) (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, AbelianHeightsNs22 b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.ConvexMeasureNs1152 γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  WittSubspaceNs266 (fun b => ∃ w, ArtinGaloisNs1820 b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → MatrixLinearLocalNs ν W

def IsMatrixLinearExistsPred506 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, ArtinGaloisNs1820 b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.CoreArithmeticNs16 β ∨ u⁻¹ ∈ M.CoreArithmeticNs16 β

def IsMatrixLinearExistsPred250 : Prop := IsCoreArithmeticPropPred44 fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S),
  IsModel X b M ∧ MatrixLinearNs364 M Φ ∧ ∀ u ∈ Φ, ∀ w, ArtinGaloisNs1820 b w u → ∃ i, M.v i = w

def IsMatrixLinearIffPred4 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b.1 M ∧ MatrixLinearNs364 M Φ ∧ Subsingleton S.ι ∧
    ∀ w, ArtinGaloisNs1820 b.1 w X.x ↔ ∃ i, M.v i = w

def PolynomialRingsStruct268 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : MatrixLinearNs52 L F t, IsAbsExistsPred288 𝒜 X Φ

def CombinatoricsGraphNs772 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ B, ArtinGaloisStruct472 L t x B → ∀ D N : ArtinGaloisNs28 K,
  (∀ (N' : ArtinGaloisNs28 K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, GeneralPosition N V u ∧ GeneralPosition N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 ψ → (∀ b, ∃ c : Ω, matrixLinearDef_900 (b.1 c) = -ψ b ∧ ∀ V, MatrixLinearNs622 b.1 V → GeneralPosition N V (algebraMap Ω K c)) →
    B D N = integrable_integral_eq_of_tendsto_lem ψ * B D (convex_measure_eq_lem_120 K t)

def IsMatrixLinearEqPred824 : Prop := ArtinGaloisNs206 → CoreArithmeticModelNs2
def IsMatrixLinearEqPred108 : Prop := ArtinGaloisNs206 → IsMatrixLinearIffPred142
def IsMatrixLinearEqPred416 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112
def IsArtinGaloisEqPred2088 : Prop := ArtinGaloisNs206 → CoreArithmeticModelNs2 → IsMatrixLinearIffPred142 → SchemesCurvesNs112 → CoreArithmeticNs2600
def IsMatrixLinearEqPred2032 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58
def IsMatrixLinearEqPred1612 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → IsAbsSumNeZeroPred4
def IsMatrixLinearEqPred184 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → IsMatrixLinearNeZeroPred12
def IsMatrixLinearEqPred1364 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → IsMatrixLinearExistsPred236
def CombinatoricsGraphValNs : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → IsMatrixLinearEqZeroPred40
def IsMatrixLinearEqPred1468 : Prop := TensorLiouvilleNs4
def IsMatrixLinearEqPred376 : Prop := ArtinGaloisNs206 → IsMatrixLinearNeZeroPred12 → IsMatrixLinearEqZeroPred40 → TensorLiouvilleNs4 → IsSumExistsPred64
def IsArtinGaloisEqPred1516 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → IsAbsSumNeZeroPred4 → IsMatrixLinearNeZeroPred12 → CoreArithmeticEvalNs
def IsMatrixLinearEqPred432 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → CoreArithmeticEvalNs → IsAbsExistsPred364
def IsMatrixLinearEqPred1144 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → IsAbsSumNeZeroPred4 → CoreArithmeticEvalNs → ConvexMeasureNs280
def IsMatrixLinearEqPred1284 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearIffPred58 → ConvexMeasureNs280 → IsMvpolyPolyIdealLtPred16
def PolynomialRingsNs1002 : Prop := ArtinGaloisNs206 → MatrixLinearNs24
def IsMatrixLinearEqPred1572 : Prop := ArtinGaloisNs206 → IsMatrixLinearExistsPred288
def IsMatrixLinearEqPred2026 : Prop := ArtinGaloisNs206 → IsMatrixLinearExistsPred288 → IsSubmoduleSumExistsPred6
def IsMatrixLinearEqPred1892 : Prop := CoreArithmeticNs48
def IsMatrixLinearEqPred846 : Prop := ArtinGaloisNs206 → MatrixLinearStruct236
def IsMatrixLinearEqPred168 : Prop := ArtinGaloisNs206 → IsLinIndepNePred
def IsMatrixLinearEqPred1618 : Prop := ArtinGaloisNs206 → IsLinIndepNePred → CoreArithmeticPointsNs
def IsMatrixLinearEqPred1940 : Prop := ArtinGaloisNs206 → SchemesCurvesNs112 → IsMatrixLinearExistsPred506
def IsMatrixLinearEqPred328 : Prop := ArtinGaloisNs206 → IsMatrixLinearExistsPred506 → IsMatrixLinearExistsPred250
def IsMatrixLinearEqPred1062 : Prop := ArtinGaloisNs206 → IsLinIndepNePred → IsMatrixLinearExistsPred506 → IsMatrixLinearIffPred4
def SchemesCurvesNs148 : Prop := ArtinGaloisNs206 → MatrixLinearStruct236 → IsMatrixLinearExistsPred250 → IsMatrixLinearIffPred4 → PolynomialRingsStruct268
def IsMatrixLinearEqPred56 : Prop := ArtinGaloisNs206 → CoreArithmeticModelNs2 → MatrixLinearNs24 → IsMatrixLinearExistsPred288 → CombinatoricsGraphNs772

end CoreArithmeticNs12

structure MatrixLinearStruct228 : Prop where
  under : CoreArithmeticNs12.CoreArithmeticModelNs2
  rings : CoreArithmeticNs12.SchemesCurvesNs112
  centre : CoreArithmeticNs12.CoreArithmeticNs2600
  one : CoreArithmeticNs12.IsMatrixLinearIffPred58
  deg : CoreArithmeticNs12.IsAbsSumNeZeroPred4
  mul : CoreArithmeticNs12.IsMatrixLinearNeZeroPred12
  val_fld_6154 : CoreArithmeticNs12.IsMatrixLinearExistsPred236
  vertical : CoreArithmeticNs12.IsMatrixLinearEqZeroPred40
  integrableMeasurableIntegralDef : CoreArithmeticNs12.IsSumExistsPred64
  combinatorics_graph_eq_lem_462 : CoreArithmeticNs12.CoreArithmeticEvalNs
  artin_galois_exists_of_abs_lem_6 : CoreArithmeticNs12.IsAbsExistsPred364
  IsAbsExistsPred204 : CoreArithmeticNs12.ConvexMeasureNs280
  core_arithmetic_eq_lem_17060 : CoreArithmeticNs12.IsMvpolyPolyIdealLtPred16
  SchemesCurvesStruct118 : CoreArithmeticNs12.MatrixLinearNs24
  val_fld_4148 : CoreArithmeticNs12.IsMatrixLinearExistsPred288
  val_fld_6410 : CoreArithmeticNs12.IsSubmoduleSumExistsPred6
  MatrixLinearNs2798 : CoreArithmeticNs12.CoreArithmeticNs48
  combinatorics_graph_lt_lem_326 : CoreArithmeticNs12.MatrixLinearStruct236
  val_fld_1064 : CoreArithmeticNs12.IsLinIndepNePred
  matrix_linear_le_lem_170 : CoreArithmeticNs12.CoreArithmeticPointsNs
  val_fld_6002 : CoreArithmeticNs12.IsMatrixLinearExistsPred506
  val_fld_1706 : CoreArithmeticNs12.IsMatrixLinearExistsPred250
  val_fld_5804 : CoreArithmeticNs12.IsMatrixLinearIffPred4
  atlas : CoreArithmeticNs12.PolynomialRingsStruct268
  statement_type_bridge : CoreArithmeticNs12.CombinatoricsGraphNs772

end Arithmetic2.Parshin
