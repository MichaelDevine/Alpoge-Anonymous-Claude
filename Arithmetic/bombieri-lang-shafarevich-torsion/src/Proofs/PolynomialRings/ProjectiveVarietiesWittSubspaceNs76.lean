import Proofs.ComplexAnalytic.ProjectiveVarietiesDefsConvexMeasureNs106

noncomputable section

open MvPolynomial NumberField Topology SmoothHypersurfaces
open Filter hiding map

namespace ProjectiveVarieties

structure WittSubspaceNs76 (s N n d a b : ℕ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) where
  P : ∀ (L : Type) [Field L], PolynomialRingsNs1434 s N L → Prop
  basic : ∀ (L : Type) [Field L] (F : PolynomialRingsNs1434 s N L), P L F →
    IsSuppSubsetPred d F ∧ IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F) ∧ ∃ I, (matrixDerivCoeffDef_2 I F).det ≠ 0
  move : ∀ (L : Type) [Field L] [CharZero L] (F : PolynomialRingsNs1434 s N L) (g : GL (Fin N) L), P L F → P L (matrixSumMatrixDef_20 g.val F)
  field : ∀ (K L : Type) [Field K] [CharZero K] [Field L] (φ : K →+* L) (F : PolynomialRingsNs1434 s N K), P L (map φ F) ↔ P K F
  generic : ∀ (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E] [IsFractionRing A E]
    (F : PolynomialRingsNs1434 s N A), IsSuppSubsetPred d F → IsIdealExistsPred84 A fun L _ φ => CharZero L → P L (map φ F) → P E (map (algebraMap A E) F)
  inj : ∀ (p : ℕ) (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (F₀ : PolynomialRingsNs1434 s N E)
    (δ₀ : Fin p → Derivation k E E), P E F₀ → (∀ (v : Fin p → E) Y, mvpolyPolySuppDef_76 (∑ i, v i • δ₀ i) F₀ = derivSumMatrixDef Y F₀ → v = 0) →
    ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E) (F : PolynomialRingsNs1434 s N A) (δ : Fin p → Derivation k A A), A.FG → T ⊆ A →
      map (A.val : A →+* E) F = F₀ → (∀ i (x : A), (δ i x : E) = δ₀ i x) →
        ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => complexAnalyticDef_88 d θ F φ (δ i)

def IsAnalyticDerivSumExistsPred : Prop := ∀ (p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), ∃ (r : ℝ) (Φ : (Fin 1 → ℂ) → A →ₐ[k] ℂ), 0 < r ∧
    Φ 0 = φ ∧ ∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) (Metric.ball 0 r) ∧
      fderiv ℂ (fun y => Φ y x) 0 (fun _ => 1) = ∑ i, v i * φ (δ i x)

def IsAnalyticDerivSumEqPred : Prop := ∀ (s N n d a b p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (F : PolynomialRingsNs1434 s N A)
  (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F) → IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) U) → ComplexAnalyticStruct8 n d a b U (fun y => complexAnalyticDef_134 (Φ y : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d F)) ∧
    ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) (y v : Fin p → ℂ),
      (∀ x, fderiv ℂ (fun y' => Φ y' x) y v = ∑ i, c i * Φ y (δ i x)) →
        derivCoeffSumDef d (fun y => complexAnalyticDef_134 (Φ y : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d F)) y v = ∑ i, c i • complexAnalyticDef_134 (Φ y : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ i) F))

def IsEuclidEqPred : Prop := ∀ (N n d a b : ℕ) (J : Type) (c R : ℝ) (θ : ConvexMeasureNs86 N J) (G : (Fin 1 → ℂ) → J → MatrixLinearNs2040 N),
  ContSuppStruct n d a b c θ → 0 < R → ComplexAnalyticStruct8 n d a b (Metric.ball 0 R) G → c * ‖mvpolyPolyDef_720 d θ G 0 fun _ => 1‖ ^ 2 ≤ 2 / R ^ 2

def IsMvpolyPolySumNeZeroPred : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (F : PolynomialRingsNs1434 s N A), ContSuppStruct n d a b c θ →
  IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => complexAnalyticDef_88 d θ F φ (δ i)) → IsComplexAnalyticPropPred δ (IsSuppAbsLePred d θ δ F)

def IsPolynomialRingsEqPred304 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : PolynomialRingsNs1434 s N A) (g : GL (Fin N) A),
  ContSuppStruct n d a b c θ → IsSuppSubsetPred d F → IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F) → IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 g.val F)) →
    IsSuppAbsLePred d θ δ (matrixSumMatrixDef_20 g.val F) = IsSuppAbsLePred d θ δ F

def IsCoeffNormSumExistsPred : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (e : PolynomialRingsNs1714 s N (N - (n + 1)) d),
  ContSuppStruct n d a b c θ → ∃ (u u' : ℕ) (B : ℝ), ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : PolynomialRingsNs1434 s N A) (φ : A →ₐ[k] ℂ) (l : Fin e.t) (R : ℝ),
    IsSuppSubsetPred d F → IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F) → 1 ≤ R → (∀ α, ‖φ (F.coeff α)‖ ≤ R) →
      IsSuppAbsLePred d θ δ F φ * ‖φ (mvpolyPolyMatrixDef_16 F (e.φ l) ^ u')‖ ^ 2 ≤
        B * R ^ (2 * u) * ∑ α : Fin p → IsMatrixSumEqPred s N d, ‖φ (Matrix.of fun i j => δ i (F.coeff (α j).1)).det‖ ^ 2

def IsValLePred10 : Prop := ∀ (s N n d a b : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (k A' A ι : Type) [Field k] [Algebra k ℂ]
  [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι] (y : ι → A')
  (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (F : PolynomialRingsNs1434 s N A),
  ContSuppStruct n d a b c θ → Algebra.adjoin k (Set.range y) = ⊤ → D' e = e * u →
  (∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) → IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F) →
    ∃ (m : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖complexAnalyticDef_88 d θ F φ D‖ ≤ B * R ^ m

def CombinatoricsGraphNs168 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (k E : Type) [Field k] [Algebra k ℂ]
  [Field E] [Algebra k E] (F₀ : PolynomialRingsNs1434 s N E), ContSuppStruct n d a b c θ → IsMatrixLinearExistsPred82 n d a b (mvpoly_poly_log_height_le_lem_8 d F₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (F : PolynomialRingsNs1434 s N A), IsPolynomialRingsPropPred50 T A' e D → A' ≤ A →
    e⁻¹ ∈ A → map (A.val : A →+* E) F = F₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧
        ∀ φ : A →ₐ[k] ℂ, IsSuppAbsLePred d θ δ F φ * ‖φ M.det‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def NormStruct10 : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ)
  (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A), 0 < p → A.FG →
  IsTranscendenceBasis k (fun i => (τ i : E)) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) → IsComplexAnalyticPropPred δ W →
  (∀ j, b j ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i j,
      ∃ β, O.valuation (s * (mvpoly_poly_eq_lem τ i : A) * (b j : E) ^ m) ≤ O.valuation (a j β : E) ^ m

def IsConvexMeasureEqPred122 (Q : ∀ (s N n d : ℕ), (∀ (L : Type) [Field L], PolynomialRingsNs1434 s N L → Prop) → Prop) : Prop :=
  ∀ (s N n d a b : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)) (𝒞 : WittSubspaceNs76 s N n d a b θ), ContSuppStruct n d a b c θ → Q s N n d 𝒞.P

def Core : Prop := IsConvexMeasureEqPred122 fun s N n d P => ∀ (p : ℕ) (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E]
  [Finite J] (τ : Fin p → E) (δ : Fin p → Derivation k E E) (F : PolynomialRingsNs1434 s N E) (h : J → GL (Fin N) E), 0 < p →
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → (∀ a b, δ a (τ b) = if a = b then 1 else 0) → P E F →
  (∀ (D : Derivation k E E) Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F → D = 0) →
    ∃ (m : ℕ) (t : E), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i,
      (∃ z : Fin p → E, O.valuation (t * mvpoly_poly_eq_lem τ i) ≤ O.valuation (Matrix.of fun b a => δ a (z b) / z b).det ^ m) ∧
      ∀ j, ArtinGaloisNs3078 (N - (n + 1)) d O (matrixSumMatrixDef_20 (h j).val F) → ∃ α : Fin p → ConvexMeasureNs106 s N →₀ ℕ,
        O.valuation (t * mvpoly_poly_eq_lem τ i) ≤ O.valuation (Matrix.of fun b a => δ a ((matrixSumMatrixDef_20 (h j).val F).coeff (α b))).det ^ m

def IsMatrixExistsPred130 : Prop := IsConvexMeasureEqPred122 fun s N n d P => ∀ (p : ℕ) (k L J : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L]
  [Finite J] (τ : Fin p → L) (F : PolynomialRingsNs1434 s N L) (h : J → GL (Fin N) L), 0 < p → AlgebraicIndependent k τ → P L F →
  (∀ (D : Derivation k L L) Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → mvpolyPolySuppDef_76 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
    ∃ (m : ℕ) (t : L), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * mvpoly_poly_eq_lem τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, ArtinGaloisNs3078 (N - (n + 1)) d O (matrixSumMatrixDef_20 (h j).val F) →
        ∃ (α : Fin p → ConvexMeasureNs106 s N →₀ ℕ) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * mvpoly_poly_eq_lem τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrixSumMatrixDef_20 (h j).val F).coeff (α b))

def PolynomialRingsNs368 : Prop := IsConvexMeasureEqPred122 fun s N n d P => ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : PolynomialRingsNs1434 s N K) (𝒯 : Set (Set K)), P K F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → IsMvpolyPolyMvpolyExistsPred2 (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin N) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrixSumMatrixDef_20 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O

def ArtinGaloisNs1770 : Prop := ∀ (s N d p : ℕ) (K : Type) [Field K] [CharZero K] (x : IsMatrixSumEqPred s N d → K) (τ : Fin p → K)
  (g : GL (Fin N) (AlgebraicClosure K)) (Q : (ConvexMeasureNs106 s N →₀ ℕ) → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (IsMatrixSumEqPred s N d) ℚ) (w : Fin p → MvPolynomial (IsMatrixSumEqPred s N d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((matrixSumMatrixDef_20 g.val (map (algebraMap K (AlgebraicClosure K)) (sumDef_518 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (y : IsMatrixSumEqPred s N d → F) (H : ℝ), Module.finrank ℚ F = r → 1 ≤ H →
    (∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
    (∀ a, PolynomialRingsNs10 H (aeval y (w a) / aeval y u₀)) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
        ∀ α, PolynomialRingsNs10 (c * H ^ c) ((matrixSumMatrixDef_20 h.val (map (algebraMap F L) (sumDef_518 y))).coeff α)

def MvpolyPolyStruct78 : Prop := ∀ (ι : Type) [Finite ι] (Q : ℕ → ∀ (F : Type) [Field F] [NumberField F], (ι → F) → Prop),
  (∀ c c', c ≤ c' → ∀ (F : Type) [Field F] [NumberField F] y, Q c F y → Q c' F y) →
  (∀ (K : Type) [Field K] [CharZero K] (x : ι → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
    ∃ (u : MvPolynomial ι ℚ) (c : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → Q c F y) →
    ∃ c, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), Q c F y

def CoreArithmeticNs1034 : Prop := IsConvexMeasureEqPred122 fun s N n d P => ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : PolynomialRingsNs1434 s N K), 0 < M → P K F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ArtinGaloisNs3078 (N - (n + 1)) d O F) → MvpolyPolyPrimeSpectrumStruct14 c M F

def IsTensorLiouvilleEventuallyPred6 : Prop := ∀ (s N n d a b : ℕ) (θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)), IsDerivSumExistsPred n d a b θ →
  ∃ 𝒞 : WittSubspaceNs76 s N n d a b θ, ∀ (L : Type) [Field L] (F : PolynomialRingsNs1434 s N L), 𝒞.P L F ↔ ComplexAnalyticNs74 n d a b F

end ProjectiveVarieties
