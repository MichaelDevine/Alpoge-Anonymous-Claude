import Proofs.CoreArithmetic.SmoothHypersurfacesCoreArithmeticStruct220
import Proofs.ArtinGalois.SmoothHypersurfacesMvpolyPolyExists
import Proofs.SchemesCurves.Log2OffBoundary
import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14

noncomputable section

open MvPolynomial Metric Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace SmoothHypersurfaces

def IsMvpolyPolyIdealExistsPred154 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm F → (∀ O : ValuationSubring K, Over k O → Log2.OffBoundary g e x O → IsMvpolyPolyMvpolyExistsPred2 O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios k p m (fun i => WittSubspaceNs904.power_2 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → Log2.IsLogOn g e x O (WittSubspaceNs904.power_2 k m τ (f i))

def MatrixLinearNs2330 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → IndependentRatios k p m fun i => WittSubspaceNs904.power_2 k m τ (f * mvpoly_poly_eq_lem τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      WittSubspaceNs904.power_2 k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def MvpolyPolyValStruct : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : ArtinGaloisNs80 ℚ K) (Δ : WittSubspaceNs904.PolynomialRingsNs1372 Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.MvpolyPolyStruct58 O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.IsPolynomialRingsPropPred14 T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.primeSpectrumIdealNormIdealDef_4 (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def MvpolyPolyStruct206 : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (ArtinGaloisNs80 k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : CombinatoricsGraphNs30 p) (R : Subalgebra k E) (h : A ≤ R) (ev : Space2 p × ℂ → R →ₐ[k] ℂ),
    PolynomialRingsNs1774 ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), mvpolyPolyDef_778 ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : mvpolyPolyDef_778 ξ t S ∈ R,
      ∀ q ∈ Z.matrix_linear_nonempty_lem_12, ev q ⟨_, hS⟩ = abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) q) ∧
    ∀ U σ, Z.IsDiffOnDiffMemPred U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : Space2 p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (convexMeasureDef_898 j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def AnalyticMatrixDetStruct : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (Space2 p)) (Φ : Space2 p → A →ₐ[k] ℂ) (g : Space2 p → ℂ)
  (V : Space2 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → IsPolynomialRingsPropPred22 δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (convexMeasureDef_898 j) = ∑ i, V y j i * Φ y (δ i a)) →
    ConvexMeasureNs1542 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, IsConvexMeasureMemPred2 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def WittSubspaceNs60 : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : CombinatoricsGraphNs30 p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  PolynomialRingsNs1774 ξ t Δ Z → (∀ b, mvpolyPolyDef_778 ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.matrix_linear_nonempty_lem_12,
    ‖abelianHeightsDef_36 (S i) q‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 (fun b => mvpolyPolyMvpolyDef_172 (X b)) 1 q) ^ m ≤ B * (1 + matrixNormSumDef q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, AbelianHeightsNs520 k x ξ m j (w a)

def Below : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : ArtinGaloisNs80 k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : CombinatoricsGraphNs30 p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : Space2 p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → PolynomialRingsNs1774 ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, mvpolyPolyDef_778 ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.IsMatrixLinearExistsPred520 w →
  (∀ q ∈ Z.matrix_linear_nonempty_lem_12, w q ≤ B + Real.log (1 + matrixNormSumDef q.1) - Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 (fun b => mvpolyPolyMvpolyDef_172 (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ AbelianHeightsNs520 k Y.x ξ (m + 1) m s

def PolynomialRingsNs246 : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : ArtinGaloisNs80 k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (mvpoly_poly_eq_lem τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure CoreArithmeticStruct84 : Prop where
  val_fld_6454 : WittSubspaceNs904.ValStruct → PolynomialRingsStruct176
  val_fld_2244 : WittSubspaceNs904.ArtinGaloisStruct396 → SumStruct32
  submoduleSubmoduleDef_18 : Log2.PolynomialRingsNs2212 → PolynomialRingsStruct350 → MatrixDetValStruct2
  reg : WittSubspaceNs904.IsPrimeEqPred → PolynomialRingsStruct350 → MatrixLinearNs2330
  val_fld_3238 : MvpolyPolyValStruct
  val_fld_328 : WittSubspaceNs904.MvpolyPolyFinrankStruct12 → MatrixLinearNs2330 → MvpolyPolyValStruct → MvpolyPolyValStruct2
  val_fld_898 : LinearRecurrenceNs140 → ConvexMeasureNs814 → IsTensorLiouvilleExistsPred → MvpolyPolyDerivStruct42 → PolynomialRingsStruct350 → MvpolyPolyStruct206
  val_fld_6024 : IsMatrixExistsPred148 → AnalyticMatrixDetStruct
  nat_deg_ne_zero_of_coeff_lem : IsMvpolyPolyLinIndepLePred → WittSubspaceNs60
  below : IsMvpolyPolyLinIndepEventuallyPred2 → MvpolyPolyLinIndepStruct2 → WittSubspaceNs60 → Below
  absDef_402 : PolynomialRingsNs246
  val_fld_1978 : PolynomialRingsShiftNs → MvpolyPolyNormStruct → MvpolyPolyStruct206 → AnalyticMatrixDetStruct → Below → PolynomialRingsNs246 → NormStruct10
  core_arithmetic_eq_lem_4706 : PolynomialRingsNs368 → MatrixLinearNs2330 → IsMvpolyPolyIdealExistsPred154
  val_fld_2106 : WittSubspaceNs904.MvpolyPolyStruct278 → MatrixLinearNs2330 → MvpolyPolyValStruct → MvpolyPolyValStruct6

structure ExplicitBounds : Prop where
  compactness : WittSubspaceNs904.ValStruct
  val_fld_5374 : WittSubspaceNs904.ArtinGaloisStruct396
  evaluation : WittSubspaceNs904.IsPrimeEqPred
  core_arithmetic_eq_lem_18594 : WittSubspaceNs904.MvpolyPolyFinrankStruct12
  val_fld_3556 : Log2.PolynomialRingsNs2212
  IsMvpolyPolyAbsEventuallyPred : LinearRecurrenceNs140
  val_fld_860 : ConvexMeasureNs814
  val_fld_6496 : IsTensorLiouvilleExistsPred
  val_fld_4980 : MvpolyPolyDerivStruct42
  val_fld_3118 : IsMatrixExistsPred148
  val_fld_3974 : IsMvpolyPolyLinIndepLePred
  val_fld_390 : MvpolyPolyNormStruct
  val_fld_5198 : IsMvpolyPolyLinIndepEventuallyPred2
  val_fld_5348 : MvpolyPolyLinIndepStruct2
  polynomial_rings_eq_lem_3246 : PolynomialRingsShiftNs
  core_arithmetic_eq_lem_8054 : WittSubspaceNs904.MvpolyPolyStruct278

theorem complex_analytic_prop_lem_44 (hm : MatrixLinearNs206) (l : CoreArithmeticStruct358) (g : CoreArithmeticStruct486) (x : CoreArithmeticStruct84) (a : ExplicitBounds) :
    (IsPolynomialRingsExistsPred12 ∧ IsMvpolyPolyPrimeSpectrumExistsPred ∧ MatrixLinearNs1456 ∧ Szpiro ∧ ArtinGaloisNs1736) ∧ IsMvpolyPolyIdealExistsPred154 ∧ IsMvpolyPolyExistsPred140 :=
  have polynomial_rings_eq_lem_3886 := x.reg a.evaluation l.val_fld_4424
  have abs_exists_lem_148 : CoreArithmeticStruct220 := ⟨x.val_fld_6454 a.compactness, x.val_fld_2244 a.val_fld_5374,
    x.val_fld_328 a.core_arithmetic_eq_lem_18594 polynomial_rings_eq_lem_3886 x.val_fld_3238, x.submoduleSubmoduleDef_18 a.val_fld_3556 l.val_fld_4424,
    x.val_fld_1978 a.polynomial_rings_eq_lem_3246 a.val_fld_390
      (x.val_fld_898 a.IsMvpolyPolyAbsEventuallyPred a.val_fld_860 a.val_fld_6496 a.val_fld_4980 l.val_fld_4424) (x.val_fld_6024 a.val_fld_3118)
      (x.below a.val_fld_5198 a.val_fld_5348 (x.nat_deg_ne_zero_of_coeff_lem a.val_fld_3974)) x.absDef_402⟩
  ⟨matrix_linear_prop_lem_2180 hm l abs_exists_lem_148, x.core_arithmetic_eq_lem_4706 (core_arithmetic_prop_lem_2122 hm l abs_exists_lem_148) polynomial_rings_eq_lem_3886,
    artin_galois_prop_lem_836 g l.val_fld_3862 l.val_fld_954 (l.val_fld_2308 l.val_fld_954) (core_arithmetic_prop_lem_2122 hm l abs_exists_lem_148)
      (x.val_fld_2106 a.core_arithmetic_eq_lem_8054 polynomial_rings_eq_lem_3886 x.val_fld_3238)⟩

end SmoothHypersurfaces
