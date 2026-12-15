import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev complexAnalyticDef_96 (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def IsArtinGaloisLePred46 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def core_arithmetic_le_lem_36 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * IsArtinGaloisLePred46 τ (x + y)
def convex_measure_eq_lem_120 (M : ℕ) (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) (c : MatrixLinearNs1568 g M) : ℂ := core_arithmetic_le_lem_36 τ (fun i => ((c i : ℕ) : ℝ) / M) y
def polynomialRingsDef_528 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def IsComplexAnalyticEqPred292 {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (polynomialRingsDef_528 K x) (y c / y c₀)
def artinGaloisDef_56 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def MatrixLinearNs2764 {M : ℕ} (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) (x : tensorLiouvilleDef_74 g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def IsExpNormExistsPred22 (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ → ∀ y,
  Real.exp (-(C * (1 + sumDef_590 τ))) ≤ ‖convex_measure_eq_lem_120 M τ y‖ ∧ ‖convex_measure_eq_lem_120 M τ y‖ ≤ C
structure CoreArithmeticNs3170 (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) : Prop where
  polynomial_rings_prop_lem_952 : ConvexMeasureCellNs8 g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)
  base : Base g M c 𝒯
  low : IsExpNormExistsPred22 g M c
  galois_mem_lem_4 : IsMatrixLinearExistsPred524 g M
structure DetStruct (g r M : ℕ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) : Prop where
  off : ∀ T ∈ absDef_574 g r, MatrixLinearNs2764 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∃ (π : complexAnalyticDef_96 r → MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (ζ : tensorLiouvilleDef_74 g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ absDef_574 g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (arithmeticAction γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ artin_galois_eq_lem_4852 g r M ↔ MatrixLinearNs1276 γ ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1122 (co M T) (co M (arithmeticAction γ.1 T))
  fin : ∃ G : Finset (IsMultiplicativeSpectrumPoint (g + r)), ∀ γ, MatrixLinearNs1276 γ → (∀ δ ∈ artin_galois_eq_lem_4852 g r M, γ * δ * γ⁻¹ ∈ artin_galois_eq_lem_4852 g r M) ∧
    ∃ γ' ∈ G, MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ artin_galois_eq_lem_4852 g r M
  polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ γ ∈ artin_galois_eq_lem_4852 g r M, (TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 γ.1) 1 ∨ r = 0 ∧ TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r, ConvexMeasureNs1122 (co M T) (co M T') → ∃ γ ∈ artin_galois_eq_lem_4852 g r M, T' = arithmeticAction γ.1 T
  core_arithmetic_eq_lem_19028 : ∀ T ∈ absDef_574 g r, ∀ (Δ : ArtinGaloisNs1088 (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  submodule_mem_lem_284 : ∃ C : ℝ, ∀ T ∈ absDef_574 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (tensorLiouvilleDef_74 g r M → ℂ), IsCompact K → (∀ x ∈ K, MatrixLinearNs2764 𝒯 x) → ∃ K' ⊆ absDef_574 g r, IsCompact K' ∧
    ∀ T ∈ absDef_574 g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) K'
structure CoreArithmeticStepNs2 (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → tensorLiouvilleDef_74 g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → tensorLiouvilleDef_74 g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, IsDegMemPred (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def CoreArithmeticStepNs2.CoreArithmeticNs16 {M : ℕ} {𝔲 : Sub r} (Z : CoreArithmeticStepNs2 g r M 𝔲) : Set (ArtinGaloisNs1088 (g + r)) :=
  {T ∈ absDef_574 g r | ∀ i, prod_eq_lem_2 Z.β (co M T) i ≠ 0 ∧ prod_eq_lem_2 Z.β' (co M T) i ≠ 0}
def CoreArithmeticStepNs2.Z {M : ℕ} {𝔲 : Sub r} (Z : CoreArithmeticStepNs2 g r M 𝔲) : Set (ArtinGaloisNs1088 (g + r)) :=
  {T ∈ absDef_574 g r | prod_eq_lem_2 Z.β (co M T) = prod_eq_lem_2 Z.β' (co M T)}

def MvpolyPolyIdealStruct148 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ absDef_314 g, (∀ y, convex_measure_eq_lem_120 M τ y ≠ 0) ∧
  (∀ y y', ConvexMeasureNs1122 (convex_measure_eq_lem_120 M τ y) (convex_measure_eq_lem_120 M τ y') → ∃ l : artinGaloisDef_1040 g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : artinGaloisDef_1040 g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => convex_measure_eq_lem_120 M τ (y + t • η) c) (s * convex_measure_eq_lem_120 M τ y c) 0) → η = 0) ∧
  ∀ x : MatrixLinearNs1568 g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (convex_measure_eq_lem_120 M τ y) P = 0) → eval x P = 0) → ∃ y, ConvexMeasureNs1122 (convex_measure_eq_lem_120 M τ y) x
def WittSubspaceNs1172 : Prop := ∀ g r, (∀ T ∈ absDef_574 g r, (∀ (x : artinGaloisDef_1040 g → ℚ) (b m : Fin r → ℚ),
    matrix_linear_ne_zero_lem_22 T (Sum.elim x (Sum.elim b (-m)) ∘ (matrix_linear_eq_lem_9940 g r).symm) = core_arithmetic_le_lem_36 (tau_2 T) (fun i => x i) (polynomial_rings_eq_lem_2610 T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (matrixLinearDef_1370 T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → matrix_linear_ne_zero_lem_22 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c) T) (combinatorics_graph_eq_lem_20 1 b c *ᵥ y) = matrix_linear_ne_zero_lem_22 T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => matrix_linear_ne_zero_lem_22 (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ fun j => suppCoeffDef k.1 j) k.2 *
      ex ((fun j => (suppCoeffDef k.1 j : ℂ)) ⬝ᵥ matrixLinearDef_1370 T *ᵥ (fun j => (suppCoeffDef k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : tensorLiouvilleDef_74 (g₁ + g) (r₁ + r) M → tensorLiouvilleDef_74 g₁ r₁ M) (π₂ : tensorLiouvilleDef_74 (g₁ + g) (r₁ + r) M → tensorLiouvilleDef_74 g r M),
    (∀ s ∈ absDef_574 g₁ r₁, ∀ T ∈ absDef_574 g r, ∀ k, co M (zmodDef_96 s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def IsMatrixLinearLePred112 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 fun M => IsExpNormExistsPred22 g M c
def IsAbelianHeightsLtPred4 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c 𝒯, CoreArithmeticNs3170 g M c 𝒯
def TendstoIntegralStruct : Prop := ∀ g (γ : IsMultiplicativeSpectrumPoint g), ∃ e : artinGaloisDef_1040 g → ℤ, (TensorLiouvilleNs68 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ absDef_314 g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, IsArtinGaloisLePred46 (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ y) = s * core_arithmetic_le_lem_36 τ (fun i => (e i : ℝ) / 2) y
def ConvexMeasureNs1604 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → DetStruct g r M 𝒯

def IsComplexAnalyticExistsPred44 : Prop := ∀ g r σ (T T' T'' : ArtinGaloisNs1088 (g + r)) u u'' α, IsMatrixLinearMemPred2 α → TensorLiouvilleStruct16 σ T T' u → TensorLiouvilleStruct16 σ (artinGaloisDef_1512 α T) T'' u'' →
  ∃ β, IsMatrixLinearMemPred2 β ∧ CoreArithmeticNs2200 u u'' α β ∧ T'' = artinGaloisDef_1512 β T'
def IsMatrixExistsPred112 : Prop := ∀ g r, (∀ σ (T T' : ArtinGaloisNs1088 (g + r)) u, TensorLiouvilleStruct16 σ T T' u →
    (∃ u', TensorLiouvilleStruct16 σ.symm T' T u' ∧ ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1) ∧
    (∀ σ' T'' u', TensorLiouvilleStruct16 σ' T' T'' u' → TensorLiouvilleStruct16 (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : ArtinGaloisNs1088 (g₁ + r₁)) u₁, TensorLiouvilleStruct16 σ s s' u₁ → TensorLiouvilleStruct16 σ (zmodDef_96 s T) (zmodDef_96 s' T') fun N => matrixLinearDef_806 (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', TensorLiouvilleStruct16 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, artin_galois_mem_lem_1100 (u' N) = artin_galois_mem_lem_1100 (u N) ∧ (u' N).submatrix (matrix_linear_eq_lem_9940 g r' ∘ .inl) (matrix_linear_eq_lem_9940 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (matrix_linear_eq_lem_9940 g r ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) 1 → ∀ T ∈ absDef_574 g r, TensorLiouvilleStruct16 (RingEquiv.refl ℂ) T (arithmeticAction γ.1 T) fun _ => γ.1
def IsComplexAnalyticExistsPred40 : Prop := ∀ g r M, 0 < M → IsMatrixLinearExistsPred524 g M → ∀ σ : ℂ ≃+* ℂ, σ (hasDerivDef_8 M) = hasDerivDef_8 M → ∀ T ∈ absDef_574 g r,
  ∃ T' u, TensorLiouvilleStruct16 σ T T' u ∧ F.ArtinGaloisNs4 (absDef_574 g r) (co M) σ T T'

def IsConvexMeasureExistsPred102 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def IsAnalyticExistsPred6 : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def IsFinrankSubmoduleAbsLePred : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ artinGaloisDef_56 K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  artinGaloisDef_56 K x + artinGaloisDef_56 (polynomialRingsDef_528 K x) y = artinGaloisDef_56 K y + artinGaloisDef_56 (polynomialRingsDef_528 K y) x ∧ (IsComplexAnalyticEqPred292 K x y ↔ artinGaloisDef_56 (polynomialRingsDef_528 K x) y = 0) ∧
  ∀ K', K ≤ K' → artinGaloisDef_56 K' x ≤ artinGaloisDef_56 K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → artinGaloisDef_56 K' x = artinGaloisDef_56 K x)
def IsDiffOnDiffNormExistsPred : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ T ∈ absDef_574 g r,
  artinGaloisDef_56 (polynomialRingsDef_528 F.AlgebraicNumbers (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T))) (co M T) + sd (tau_2 T) ≤ finrankDef_12 (submoduleDef_14 T) T
def IsAbsMemPred40 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, ConvexMeasureNs1540 𝔥 T →
  T ∈ closure {T' ∈ submoduleAbsDef 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.AlgebraicNumbers}
def CoreArithmeticNs2082 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, ConvexMeasureNs1540 𝔥 T →
  (∀ T' ∈ submoduleAbsDef 𝔥 T, artinGaloisDef_56 F.AlgebraicNumbers (co M T') ≤ finrankDef_12 𝔥 T) ∧ (∃ T' ∈ submoduleAbsDef 𝔥 T, artinGaloisDef_56 F.AlgebraicNumbers (co M T') = finrankDef_12 𝔥 T ∧
    submoduleAbsDef 𝔥 T ⊆ F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) F.AlgebraicNumbers T') ∧ F.IsMvpolyPolySubmoduleEqZeroPred (co M) F.AlgebraicNumbers (submoduleAbsDef 𝔥 T) ∧
  ∀ x, MatrixLinearNs2764 𝒯 x → (∀ k (P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ submoduleAbsDef 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ submoduleAbsDef 𝔥 T, ConvexMeasureNs1122 (co M T') x
def ArtinGaloisStruct8 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → (∃ h_step_hyp_59978, F.ArtinGaloisNs80 (absDef_574 g r) (co M) h_step_hyp_59978) ∧ F.IsMvpolyPolySubmoduleEqZeroPred (co M) F.AlgebraicNumbers (absDef_574 g r)
def IsMatrixEventuallyPred2 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : TensorLiouvilleNs16 g r M 𝔲),
  (∃ 𝒮 : Set (CoreArithmeticStepNs2 g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ absDef_574 g r, ∃ Z ∈ 𝒮, T ∈ Z.CoreArithmeticNs16) ∧ ∀ Z : CoreArithmeticStepNs2 g r M 𝔲, ∀ T ∈ Z.CoreArithmeticNs16,
    submoduleAbsDef (subsetEqualIndicator g 𝔲) T ⊆ Z.CoreArithmeticNs16 ∧ (submoduleAbsDef (subsetEqualIndicator g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → IsComplexAnalyticEqPred292 ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : ArtinGaloisNs1088 (g + r) in 𝓝[absDef_574 g r] T, Matrix.of (S T') ∈ submoduleMatrixSubmoduleDef ℂ 𝔲 ∧ T' + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (S T')) ∈ Z.Z
def AbsStruct78 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : TensorLiouvilleNs16 g r M 𝔲), F.IsMvpolyPolySubmoduleEqZeroPred D.θ F.AlgebraicNumbers (absDef_574 g r) ∧
  (∀ (K : Subfield ℂ), F.IsMvpolyPolyCoeffExistsPred32 D.θ K ⊆ F.IsMvpolyPolyCoeffExistsPred32 (co M) K ∧ (∀ W, F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ K) W ↔
    F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 (co M) K) W ∧ ∀ T ∈ W, submoduleAbsDef (subsetEqualIndicator g 𝔲) T ⊆ W) ∧
    ∀ T ∈ absDef_574 g r, artinGaloisDef_56 K (D.θ T) ≤ artinGaloisDef_56 K (co M T) ∧ artinGaloisDef_56 K (co M T) ≤ artinGaloisDef_56 K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (D.core_arithmetic_eq_lem_236 K T) = artinGaloisDef_56 K (D.θ T)) ∧
      (submoduleAbsDef (subsetEqualIndicator g 𝔲) T ⊆ F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) K T → artinGaloisDef_56 K (co M T) = artinGaloisDef_56 K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, MatrixLinearNs1276 γ → F.CoreArithmeticNs262 (absDef_574 g r) D.polynomial_rings_iff_lem_218 fun T T' => T ∈ absDef_574 g r ∧ T' = arithmeticAction γ.1 T
def IsMvpolyPolyAbsExistsPred10 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (𝔮 𝔟 val_fld_1926 : Lie (g + r)) val_fld_1400 (a a' : ArtinGaloisNs1088 (g + r)), ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 → ConvexMeasureNs1540 𝔮 a →
  a' ∈ submoduleAbsDef 𝔟 a → ConvexMeasureNs1540 val_fld_1926 a' →
    (∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) (D₁ : TensorLiouvilleNs16 g r M val_fld_1400), subsetEqualIndicator g 𝔲 ≤ 𝔟 → IsComplexAnalyticEqPred292 F.AlgebraicNumbers (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgebraicNumbers) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ γ' ∈ artin_galois_eq_lem_4852 g r M, ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 p) ∧ ConvexMeasureNs1540 val_fld_1926 (arithmeticAction γ'.1 p') ∧ arithmeticAction γ'.1 p' ∈ submoduleAbsDef 𝔟 (arithmeticAction γ.1 p)
end OptimalSubvarieties
