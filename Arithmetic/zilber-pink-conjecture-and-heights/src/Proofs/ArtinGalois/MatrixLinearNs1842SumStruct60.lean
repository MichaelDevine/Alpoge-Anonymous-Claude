import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 IsExpAbsExistsPred ArtinGaloisClosureNs tensor_liouville_le_lem_2 ConvexMeasureNs1988 ConvexMeasureNs104 IsArtinGaloisPropPred116 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure SumStruct60 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : ArtinGaloisFramesNs (g + r) → F) : Prop where
  pure : MatrixLinearNs2372.ComplexAnalyticNs108.WittSubspaceNs1120 h ζ fun a => u (matrix_det_eq_lem a)
  even : ∀ a, u (-a) = u a
  convex_measure_exists_lem_240 : ∀ a n, u (a + (2 * h) • matrix_det_eq_lem n) = ζ (4 * h ^ 2 * sumDef_8 n + 2 * h * coreArithmeticDef_62 (matrix_det_eq_lem n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (coreArithmeticDef_62 (low ℤ g j) a) * u a
  core_arithmetic_prop_of_sum_lem_62 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : artinGaloisDef_1040 g → Fin 2,
    ζ (2 * h * coreArithmeticDef_62 y (matrix_det_eq_lem (coreArithmeticDef_20 e))) * (u (a + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)) * u (b + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)) * u (c + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)) *
      u (d + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)))
  nz : ∀ a, ∃ e, u (a + h • matrix_det_eq_lem e) ≠ 0
def IsArtinGaloisLtPred8 : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ absDef_574 g r, SumStruct60 h (coreArithmeticDef_2886 h) fun a => matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (2 * h)
def MatrixLinearNs16 (L : ℕ) (a : AbelianHeightsNs14 (g + r) ℤ) : Prop := TensorLiouvilleNs68 32 (artin_galois_mem_lem_1100 a) 1 ∧
  TensorLiouvilleNs68 (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j))
def ArtinGaloisNs636 (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (tensorLiouvilleDef_74 g r M), IsAbsProdExistsPred U ∧ ∀ c ∈ U, O.valuation (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) = 1
def IsValExistsPred10 : Prop := ∀ g r M (L : ℕ) (c₀ : MatrixLinearNs1568 g M), 64 ∣ M → Odd L → ∀ T ∈ absDef_574 g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : AbelianHeightsNs14 (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → ArtinGaloisNs636 c₀ T O → MatrixLinearNs16 L a → MatrixLinearNs16 L b →
  (∀ x, MatrixLinearNs2108 L x → O.valuation (matrix_linear_le_lem_562 L c₀ T (a *ᵥ x) - κ * matrix_linear_le_lem_562 L c₀ T (b *ᵥ x)) < 1) → TensorLiouvilleNs68 L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, MatrixLinearNs2108 L x → matrix_linear_le_lem_562 L c₀ T (a *ᵥ x) = κ * matrix_linear_le_lem_562 L c₀ T (b *ᵥ x))
def IsArtinGaloisExistsPred458 : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : MatrixLinearNs1568 g M), ∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r,
  OptimalSubvarieties.co M T (none, c₀) ≠ 0 → σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M → (∀ c, σ (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T' c) →
  ∃ u, TensorLiouvilleStruct16 σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (coreArithmeticDef_2886 (2 * L) 1) = coreArithmeticDef_2886 (2 * L) 1 → MatrixLinearNs16 L (u N)) ∧
    ∀ a, σ (matrix_linear_le_lem_562 L c₀ T a) = MatrixLinearNs1842.hasDerivDef_8 M ^ k * matrix_linear_le_lem_562 L c₀ T' (u N *ᵥ a)
def IsArtinGaloisExistsPred200 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : MatrixLinearNs1568 g M) (γ : IsMultiplicativeSpectrumPoint (g + r)), γ ∈ artin_galois_eq_lem_4852 g r M → TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) 1 → AbelianHeightsNs16 M γ ∧
  (∀ L, MatrixLinearNs16 L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ absDef_574 g r, OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, matrix_linear_le_lem_562 L c₀ T a = MatrixLinearNs1842.hasDerivDef_8 M ^ k * matrix_linear_le_lem_562 L c₀ (arithmeticAction γ.1 T) (γ.1 *ᵥ a)) ∧
    (TensorLiouvilleNs68 (32 * L ^ 2 * M ^ 2) γ.1 1 → matrix_linear_le_lem_562 L c₀ (arithmeticAction γ.1 T) = matrix_linear_le_lem_562 L c₀ T)
def IsValMemPred2 : Prop := ∀ g r M m, Lw g M → ∀ (I : MatrixLinearNs1768 g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  ArtinGaloisNs1958 I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → PolynomialRingsNs2078 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → ArtinGaloisNs1728 O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    CoreArithmeticNs3660 L (submoduleMatrixDef L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (matrix_linear_le_lem_562 L c₀ T) (matrix_linear_le_lem_562 L c₀ T') O (.inl a : MatrixLinearSizeNs2 g r M)
def IsPrimeCoprimeValExistsPred : Prop := ∀ g r M, Lw g M → ∀ (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), PolynomialRingsNs1702 M T k y → OptimalSubvarieties.co M T (none, c₀) ≠ 0 → PolynomialRingsNs2078 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ ArtinGaloisNs2240 (l ^ n) N ∧ ArtinGaloisNs2462 (l ^ n) (combinatorics_graph_mem_lem_360 𝔲 T) N ∧
    ∀ a η D j, IsValLtPred2 (l ^ n) z (matrix_linear_le_lem_562 (l ^ n) c₀ T) O a η D j → IsAbsExistsPred382 (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure CoreArithmeticNs3620 (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → ArtinGaloisFramesNs (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : ArtinGaloisNs1088 (g + r))
def CoreArithmeticNs3620.IsArtinGaloisEqPred476 (G : CoreArithmeticNs3620 g r 𝕃) (c₀ : MatrixLinearNs1568 g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : ArtinGaloisNs1088 (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = coreArithmeticDef_2886 (2 * L) k) ∧ ∀ a, MatrixLinearNs2108 L a →
    φ (w ^ e * G.U L a) = φ w ^ e * matrix_linear_le_lem_562 L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * matrix_linear_le_lem_562 L c₀ T' a
def CoreArithmeticNs3620.ConvexMeasureSitesNs2 (G : CoreArithmeticNs3620 g r 𝕃) (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) (ξ : Fin m → 𝕃) : Prop := ArtinGaloisNs1958 I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = coreArithmeticDef_2886 (2 * L) k) ∧ ∀ a, G.j (G.U L a) = matrix_linear_le_lem_562 L c₀ G.T a ∧ G.j (G.U' L a) = matrix_linear_le_lem_562 L c₀ G.T' a
def CoreArithmeticNs3620.K (G : CoreArithmeticNs3620 g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (CoreArithmeticNs98 T) 𝕃 :=
  IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | MatrixLinearNs2108 L a} ∪ G.U' L '' {a | MatrixLinearNs2108 L a})
structure PolynomialRingsNs280 (I : MatrixLinearNs1768 g r M m) (C : ℕ) (t : MatrixLinearSizeNs2 g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ArtinGaloisNs80 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := WittSubspaceNs134 (SchemesCurvesNs400 g r) (Option (Fin n)) (Fin m)
structure CoreArithmeticNs1612 (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  IsNormLePred22 : ConvexMeasureNs1758 c Y (mvpolyPolyMvpolyDef_4 J) S Γ ρ
  st : ∀ j γ, AbelianHeightsNs16 M (ρ j γ)
  matrix_linear_nonempty_lem_12 : ∀ p ∈ S, ArtinGaloisNs1958 I c₀ (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) p.2.2 ∧ ∃ φ : mvpolyPolyDef_588 T →+* ℂ,
    p.1 = mvpolyPolyDef_574 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ mvpolyPolyDef_588 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvpolyPolyDef_146 T J) ^ k
def CoreArithmeticNs1252 (G : CoreArithmeticNs3620 g r 𝕃) (c₀ : MatrixLinearNs1568 g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = mvpolyPolyDef_574 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.IsArtinGaloisEqPred476 c₀ (T 0) e L φ (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1)
end
def IsArtinGaloisExistsPred370 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  PolynomialRingsNs280 I C t S X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, CoreArithmeticNs1612 I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = mvpolyPolyDef_574 (fun i => val ev (T i)) ∧ norm_abs_exists_lem_4 false p.2.1 = T₁ ∧ norm_abs_exists_lem_4 true p.2.1 = T₂ ∧ p.2.2 = S
def IsFinrankExistsPred162 : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : CoreArithmeticNs3620 g r 𝕃) (L : ℕ), PolynomialRingsNs280 I C t S X Z T ξ ev N → Odd L → G.ConvexMeasureSitesNs2 I c₀ ξ → (∀ k, G.ζ L k ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧
  (∀ a, MatrixLinearNs2108 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧ FiniteDimensional (CoreArithmeticNs98 T) (G.K L T ξ) ∧
  Module.finrank (CoreArithmeticNs98 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) ∧ ∀ i, CoreArithmeticNs1650 T (x i) (X ^ c) (2 ^ X ^ c)
def IsMvpolyPolyEqPred38 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : CoreArithmeticNs3620 g r 𝕃) (l : ℕ), PolynomialRingsNs280 I C t S X Z T ξ ev N → CoreArithmeticNs1612 I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.ConvexMeasureSitesNs2 I c₀ ξ →
    CoreArithmeticNs82 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def IsArtinGaloisExistsPred150 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  PolynomialRingsNs280 I C t S X Z T ξ ev N → CoreArithmeticNs1612 I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : CoreArithmeticNs3620 g r 𝕃) (e₀ : ℕ),
    G.ConvexMeasureSitesNs2 I c₀ ξ ∧ G.T = norm_abs_exists_lem_4 false p₀.2.1 ∧ G.T' = norm_abs_exists_lem_4 true p₀.2.1 ∧ p₀.1 = mvpolyPolyDef_574 (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, CoreArithmeticNs1252 G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ CoreArithmeticNs1252 G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, CoreArithmeticNs1252 G c₀ e L T ξ (fun a => G.j (σ a)) p
def IsArtinGaloisExistsPred322 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β convex_measure_exists_lem_240 R, PolynomialRingsNs280 I C t S X Z T ξ ev N → CoreArithmeticNs1612 I c₀ T ξ c Y J 𝒮 Γ ρ → MatrixLinearNs1132 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) 𝒮 Γ ρ Y s y k β convex_measure_exists_lem_240 R → ∀ i,
    (∀ j, IsMvpolyPolyAnalyticExistsPred4 s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) q) →
      ∃ κ, CoreArithmeticNs3758 ρ (fun u => (β i u).1) κ (R i) t)
def IsPrimeValLtPred2 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))) ρ s y k β convex_measure_exists_lem_240 R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, PolynomialRingsNs280 I C t S X Z T ξ ev N →
  CoreArithmeticNs1612 I c₀ T ξ c Y J 𝒮 Γ ρ → MatrixLinearNs1132 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) 𝒮 Γ ρ Y s y k β convex_measure_exists_lem_240 R → CoreArithmeticNs28 s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  CoreArithmeticNs3758 ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, CoreArithmeticNs1194 (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := IsAbsEqPred26 γ.1 (β i u₀)
    (CoreArithmeticNs170 (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (matrix_linear_le_lem_562 (l ^ n₀) c₀ (norm_abs_exists_lem_4 false q.1)) (matrix_linear_le_lem_562 (l ^ n₀) c₀ (norm_abs_exists_lem_4 true q.1)) O t ↔
      𝓗 (IsIntegralExistsPred ρ κ (R i) γ t))
def IsValNeZeroPred2 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : CoreArithmeticNs3620 g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), PolynomialRingsNs280 I C t S X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ S → Odd L →
  G.ConvexMeasureSitesNs2 I c₀ ξ → G.IsArtinGaloisEqPred476 c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, MatrixLinearNs2108 L a → T 0 ^ e * G.U L a ∈ mvpolyPolyDef_588 T ∧ T 0 ^ e * G.U' L a ∈ mvpolyPolyDef_588 T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → CoreArithmeticNs3660 L 𝓗 (S I.ζ) (S I.z) (matrix_linear_le_lem_562 L c₀ T₁) (matrix_linear_le_lem_562 L c₀ T₂) w t →
  CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → IsArtinGaloisPropPred116 T (G.K L T ξ) ev w O →
  (t.isLeft → IsArtinGaloisExistsPred496 L (ξ I.ζ) (G.U L) (G.U' L) O M) → CoreArithmeticNs170 L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def IsMvpolyPolyFinrankExistsPred12 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), PolynomialRingsNs280 I C t S X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ S → X ^ c ≤ Z → PolynomialRingsNs2078 𝔲 →
  Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₁) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₂) → CoreArithmeticNs96 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (CoreArithmeticNs1070 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < CoreArithmeticNs1070 ∧
    CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → X ^ c < l → ∃ (n₀ e : ℕ) (G : CoreArithmeticNs3620 g r 𝕃) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[CoreArithmeticNs98 T] 𝕃)), 0 < n₀ ∧ PolynomialRingsNs280 I C t S X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ∧ G.ConvexMeasureSitesNs2 I c₀ ξ ∧
      G.IsArtinGaloisEqPred476 c₀ (T 0) e (l ^ n₀) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16) T₁ T₂ ∧
      (∀ a, MatrixLinearNs2108 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ mvpolyPolyDef_588 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ mvpolyPolyDef_588 T) ∧
      CoreArithmeticNs82 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) ∧ IsSaturated O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → IsArtinGaloisExistsPred496 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) M) ∧
        (CoreArithmeticNs170 (l ^ n₀) (submoduleMatrixDef (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) t → tensor_liouville_le_lem_2 (G.K l T ξ) σ ∈ 𝓑)
def IsArtinGaloisEqPred1448 : Prop := IsMvpolyPolyFinrankExistsPred64 → IsArtinGaloisExistsPred370 → IsFinrankExistsPred162 → IsMvpolyPolyEqPred38 → IsArtinGaloisExistsPred150 → IsArtinGaloisExistsPred322 → IsPrimeValLtPred2 → IsArtinGaloisExistsPred200 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyFinrankIffPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyValIffPred4 →
  MatrixLinearNs2372.ComplexAnalyticNs108.NcardStruct14 → MatrixLinearNs2372.ComplexAnalyticNs108.DisjointNcardStruct → IsMvpolyPolyFinrankExistsPred12
def IsArtinGaloisEqPred642 : Prop := CurveReduction.IsMvpolyPolyAbsExistsPred14 → CurveReduction.IsMvpolyPolyFinrankExistsPred16 → CurveReduction.PolynomialRingsStruct424 → MatrixLinearNs2372.ComplexAnalyticNs108.MvpolyPolyStruct108 → IsMvpolyPolyFinrankExistsPred12 → IsFinrankExistsPred162 → IsValNeZeroPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78 → MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred → IsValNormNeZeroPred → CoreArithmeticNs3752 →
  MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyTotDegExistsPred32 → IsFinrankValExistsPred2
def IsArtinGaloisEqPred170 : Prop := CoreArithmeticNs1734 → IsFinrankValExistsPred2 → IsValMemPred2 → IsArtinGaloisExistsPred458 → IsFinrankLtPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68 → CoreArithmeticNs3752 → ConvexMeasureNs1604 → IsMatrixLinearIffPred48 → IsCoreArithmeticEqPred2966
def IsArtinGaloisEqPred960 : Prop := IsFinrankValExistsPred2 → IsPrimeCoprimeValExistsPred → CoreArithmeticNs3752 → WittSubspaceNs1172 → IsMatrixLinearIffPred138 → IsMatrixLinearExistsPred192
end OptimalSubvarieties.MatrixLinearNs1842
