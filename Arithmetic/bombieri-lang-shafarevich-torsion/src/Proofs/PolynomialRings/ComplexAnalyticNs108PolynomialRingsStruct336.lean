import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGaloisNs950
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def PolynomialRingsStruct336 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.ArtinGaloisNs4 X θ σ p p') → F.IsMvpolyPolySubmoduleEqZeroPred θ K X
def IsMvpolyPolyExistsPred210 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∀ c₀ : MatrixLinearNs1568 g M, ∃ 𝓔 : Finset (MvPolynomial (Option (MatrixLinearNs1568 g M)) ℤ),
  (∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim (ex (1 / (8 * M ^ 2))) (artin_galois_eq_lem_56 M c₀ τ)) f = 0) ∧
  ∀ x : MatrixLinearNs1568 g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, IsCardExistsPred94 T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 ∧ artin_galois_eq_lem_56 M c₀ τ = x
def MvpolyPolyStruct108 : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def IsPolynomialRingsExistsPred160 : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : CoreArithmeticNs30 g M m) t, ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def IsMvpolyPolyCardExistsPred32 : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ CoreArithmeticNs1650 T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ CurveReduction.deg_ne_lem T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : MatrixLinearNs1428.ComplexAnalyticNs60 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    MatrixLinearNs1270 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : mvpolyPolyDef_588 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      MatrixLinearNs1428.zmodDef_250 (Q.P k) (mvpolyPolyDef_574 fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[CoreArithmeticNs98 T] L) k, σ (b k) ≠ b k → ∃ x ∈ mvpolyPolyDef_588 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * mvpolyPolyDef_146 T J) ^ i
def PolynomialRingsStruct452 : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : mvpolyPolyDef_588 T →+* ℂ), (∀ k, ξ k ∈ mvpolyPolyDef_588 T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : mvpolyPolyDef_588 T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def IsPolynomialRingsExistsPred364 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    CoreArithmeticNs1474 I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = mvpolyPolyDef_574 (fun i => val ev (T i)) ∧ lin_indep_iff_of_mvpoly_poly_lem p.2 = τ ∧ matrix_linear_iff_of_mvpoly_poly_lem_2 p.2 = τ' ∧ p.2.2 = S
def IsPolynomialRingsExistsPred442 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ → IsMvpolyPolyExpExistsPred16 c Y 𝒮
def IsPolynomialRingsExistsPred418 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition g L), ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.ConvexMeasureSitesNs2 I c₀ l ξ →
  (∀ k, G.ζ k ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧ 2 ^ g * N * G.U' a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) ∧ ∀ i, CoreArithmeticNs1650 T (x i) (X ^ c) (2 ^ X ^ c)
def IsPolynomialRingsPropPred40 {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPosition g L) (c₀ : MatrixLinearNs1568 g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : MatrixLinearNs1090 g n m) : Prop :=
  p.1 = mvpolyPolyDef_574 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.IsArtinGaloisEqPred476 c₀ l φ (lin_indep_iff_of_mvpoly_poly_lem p.2) (matrix_linear_iff_of_mvpoly_poly_lem_2 p.2)
def IsPolynomialRingsExistsPred454 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ mvpolyPolyDef_588 T) → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : GeneralPosition g L, G.ConvexMeasureSitesNs2 I c₀ l ξ ∧ IsPolynomialRingsPropPred40 G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, IsPolynomialRingsPropPred40 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      IsPolynomialRingsPropPred40 G c₀ l T ξ (fun a => G.j (σ a)) p
def MatrixLinearStruct122 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPosition g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ mvpolyPolyDef_588 T) → (∀ a, G.U a ∈ mvpolyPolyDef_588 T ∧ G.U' a ∈ mvpolyPolyDef_588 T) → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.ConvexMeasureSitesNs2 I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, IsPolynomialRingsPropPred40 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, IsPolynomialRingsPropPred40 G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def IsMvpolyPolyFinrankIffPred2 : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (CoreArithmeticNs98 T) L) [FiniteDimensional (CoreArithmeticNs98 T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[CoreArithmeticNs98 T] L)),
  CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = tensor_liouville_le_lem_2 E σ) →
  (∀ ι : E →ₐ[CoreArithmeticNs98 T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, IsSaturated O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (CoreArithmeticNs98 T) E
def IsMvpolyPolyAnalyticExistsPred4 {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f MatrixLinearNs4 ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ MatrixLinearNs4,
    P.eval₂ (MvPolynomial.aeval (convex_measure_eq_lem_4730 r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def IsTendstoExistsPred4 (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def PolynomialRingsStruct390 : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), IsMvpolyPolyAnalyticExistsPred4 r y f → (∃ u ∈ MatrixLinearNs4, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ IsTendstoExistsPred4 f ρ
def IsMvpolyPolyValIffPred4 : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (convex_measure_eq_lem_4730 r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    CurveReduction.Over (mvpolyPolyDef_146 fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ MatrixLinearNs4 ∧
    (∀ f, IsMvpolyPolyAnalyticExistsPred4 r y f → f u₀ = 0 → ∀ u ∈ MatrixLinearNs4, f u = 0) ∧ ∀ f f' ρ ρ', IsMvpolyPolyAnalyticExistsPred4 r y f → IsMvpolyPolyAnalyticExistsPred4 r y f' → IsTendstoExistsPred4 f ρ → IsTendstoExistsPred4 f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def IsPolynomialRingsExistsPred170 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : MatrixLinearNs1568 g M), ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (artin_galois_eq_lem_56 M c₀ τ c) = artin_galois_eq_lem_56 M c₀ τ' c) →
  ∃ u, SchemesCurvesNs244 σ τ τ' u ∧ TensorLiouvilleNs68 (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (subsetEqualIndicator l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * subsetEqualIndicator l c₀ τ' (u N *ᵥ a)
def IsArtinGaloisExistsPred578 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition g L), ArtinGaloisNs80 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.ConvexMeasureSitesNs2 I c₀ l ξ →
  FiniteDimensional (CoreArithmeticNs98 T) (G.K T ξ) ∧ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) ≤ (X + l) ^ c
def IsMvpolyPolyPrimeEqPred2 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPosition g L), ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.ConvexMeasureSitesNs2 I c₀ l ξ → CoreArithmeticNs82 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def IsPolynomialRingsLtPred112 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ mvpolyPolyDef_588 T) → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ → MatrixLinearNs118 𝒮 r y β →
  (∀ i, IsMvpolyPolyAnalyticExistsPred4 r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    IsMvpolyPolyAnalyticExistsPred4 r y (fun u => subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem (β u)) a) ∧ IsMvpolyPolyAnalyticExistsPred4 r y fun u => subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 (β u)) a
def CombinatoricsGraphNs804 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β convex_measure_exists_lem_240 R, ArtinGaloisNs2300 I c₀ t τ τ' S X Z T ξ ev N → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ →
  MvpolyPolyStruct194 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) 𝒮 Γ ρ Y r y k β convex_measure_exists_lem_240 R → ∀ i, (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ artin_galois_exists_of_submodule_lem g M, TensorLiouvilleNs68 32 κ.1 1 ∧ ∃ b, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ ≠ 0 ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b ∧
    MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β i u).1) (complexAnalyticDef_36 κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def NcardStruct14 : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → ArtinGaloisClosureNs K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def IsPrimeExistsPred188 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∀ (c₀ : MatrixLinearNs1568 g M) (τ : ℂ → ArtinGaloisNs1088 g) (z : ℂ → ℂ) (R : IsMultiplicativeSpectrumPoint g) (e l : ℕ) (s₀ : ℚ) (N : AbelianHeightsNs14 g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ artin_galois_exists_of_submodule_lem g M → TensorLiouvilleNs68 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → PolynomialRingsNs660 (R.1 - 1) →
  (∀ u ∈ MatrixLinearNs4, τ u ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ u) c₀ ≠ 0 ∧ τ (u + e) = arithmeticAction R.1 (τ u) ∧ z (u + e) = z u) →
  IsTendstoExistsPred4 z s₀ → CoreArithmeticNs1746 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : ArtinGaloisFramesNs g) (D k : ℕ) (q : ℚ), 0 < D ∧ IsTendstoExistsPred4 (fun u => subsetEqualIndicator l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ IsAbsExistsPred382 l N s a D k) → ∃ b : ℤ, CoreArithmeticNs1746 l (s • (R.1 - 1) - b • N)
def IsAnalyticEqPred : Prop := ∀ g (y : artinGaloisDef_1040 g → ℚ), AnalyticOnNhd ℂ (fun v : complexAnalyticDef_90 g => mvpolyPolyDef_720 (sym v) y) (MatrixLinearNs1428.ArtinGaloisNs2080 g)
def IsPolynomialRingsExistsPred286 : Prop := ∀ g M, ConvexMeasureSitesNs g M → ∀ (c₀ : MatrixLinearNs1568 g M) (γ : IsMultiplicativeSpectrumPoint g), γ ∈ artin_galois_exists_of_submodule_lem g M → TensorLiouvilleNs68 4 γ.1 1 → TensorLiouvilleNs68 (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) c₀ ≠ 0 ∧ artin_galois_eq_lem_56 M c₀ (arithmeticAction γ.1 τ) = artin_galois_eq_lem_56 M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, subsetEqualIndicator l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * subsetEqualIndicator l c₀ (arithmeticAction γ.1 τ) (γ.1 *ᵥ a)) ∧
      (TensorLiouvilleNs68 (32 * l ^ 2 * M ^ 2) γ.1 1 → subsetEqualIndicator l c₀ (arithmeticAction γ.1 τ) = subsetEqualIndicator l c₀ τ)
def IsValIffPred16 : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : ArtinGaloisFramesNs g → E) (t : SchemesCurvesNs588 g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (IsArtinGaloisExistsPred496 ω U U' (O.comap ι) ↔ IsArtinGaloisExistsPred496 (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (CoreArithmeticNs170 l v v' ω z U U' (O.comap ι) t ↔ CoreArithmeticNs170 l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def CoreArithmeticNs28 {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ MatrixLinearNs4 ∧
  (∀ f, IsMvpolyPolyAnalyticExistsPred4 r y f → f u₀ = 0 → ∀ u ∈ MatrixLinearNs4, f u = 0) ∧ ∀ f f' ρ ρ', IsMvpolyPolyAnalyticExistsPred4 r y f → IsMvpolyPolyAnalyticExistsPred4 r y f' → IsTendstoExistsPred4 f ρ → IsTendstoExistsPred4 f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g) (l : ℕ) (v v' : PlacedSiteTensor g ℤ) (κ : IsMultiplicativeSpectrumPoint g) (R : Γ) (γ : Γ) :
    SchemesCurvesNs588 g M → Prop
  | .inl _ => CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * R * γ⁻¹)).1 - 1))
def IsPrimeNeZeroPred16 : Prop := ∀ g M m n, ConvexMeasureSitesNs g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CoreArithmeticNs30 g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : IsMultiplicativeSpectrumPoint g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ mvpolyPolyDef_588 T) → Is I X ξ t → ξ I.z ≠ 0 → CoreArithmeticNs1474 I c₀ T ξ Y J 𝒮 Γ ρ → MatrixLinearNs118 𝒮 r y β → CoreArithmeticNs28 r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ MatrixLinearNs4, β (u + e) = IsAbsEqPred26 R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → PolynomialRingsNs660 ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ artin_galois_exists_of_submodule_lem g M ∧ TensorLiouvilleNs68 32 κ.1 1 ∧ ∃ b, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ ≠ 0 ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β u).1) b ∧
    MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β u).1) (complexAnalyticDef_36 κ b)) →
  (t.isLeft → IsArtinGaloisExistsPred496 ((β u₀).2 I.ζ) (subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem (IsAbsEqPred26 γ.1 (β u₀)))) (subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 (IsAbsEqPred26 γ.1 (β u₀)))) O) ∧
  (CoreArithmeticNs170 l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem (IsAbsEqPred26 γ.1 (β u₀)))) (subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 (IsAbsEqPred26 γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def DisjointNcardStruct : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end MatrixLinearNs2372.ComplexAnalyticNs108
