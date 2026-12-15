import Proofs.ComplexAnalytic.MixedShimuraMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ)
structure NormMatrixDetStruct (k : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B → ∀ g : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ matrixLinearDef_1292 D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) * f B
  submodule_mem_lem_284 : ∀ μ B, IsFrame D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def IsNormAbsExistsPred8 : Set (IsPolynomialRingsEqPred490 n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ),
  (∀ χ ∈ s, NormMatrixDetStruct D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : IsPolynomialRingsEqPred490 n ℂ) : CoreArithmeticNs1920 n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def SchemesCurvesNs262.IsWittSubspaceLePred2 : SchemesCurvesNs262 n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, matrixLinearDef_1292] }
structure CoreArithmeticNs40 {g : ℕ} (r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r) where
  ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : IsPolynomialRingsEqPred490 n ℂ → B.P r
  IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 ∧ ∀ A, A ∈ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  matrix_linear_le_of_matrix_lem_2 : ∀ x, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -OptimalSubvarieties.IsConvexMeasureLtPred g r ∧
    ∀ x ∈ matrixLinearDef_1292 D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ matrixLinearDef_1292 D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ mvpoly_poly_eq_lem_10 x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    OptimalSubvarieties.matrixLinearDef_1292 x.1 = (2 * I) • ∑ i, μ i • OptimalSubvarieties.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → IsPolynomialRingsEqPred490 n ℚ) i => ∑ j, ρ (v j) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inl i)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ matrixLinearDef_1292 D.L D.w ℚ 1} Set.univ
  polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ s ∈ matrixLinearDef_1292 D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
def CoreArithmeticNs40.IsSubmoduleAbsExistsPred58 (U : MatrixLinearNs1520 n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = OptimalSubvarieties.artin_galois_mem_lem_1100 (e.ρ x) ∧ z = MatrixLinearNs806.card_abs_prod_le_lem B.e a (e.α *ᵥ x)})
def CoreArithmeticNs40.IsComplexAnalyticIffPred (M : ℕ) (Γ : Subgroup (matrixLinearDef_768 n)) : Prop := SchemesCurvesGaloisNs D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x) ∧
  ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (e.σ μ' ∈ abelian_heights_le_lem_94 M {e.σ μ} ↔ Eqv D.IsWittSubspaceLePred2 Γ μ μ') ∧
    (e.σ μ' ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def ComplexAnalyticNs36 (Q : ∀ (n : ℕ), SchemesCurvesNs262 n → IsPolynomialRingsEqPred490 n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ matrix_linear_nonempty_lem_12 D → Q n D μ₀
def IsPolynomialRingsEqPred1054 (Q : ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r), CoreArithmeticNs40 D μ₀ r B 𝔲 → Prop) : Prop :=
  ComplexAnalyticNs36 fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def IsPolynomialRingsPropPred60 (Q : ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (_ : IsPolynomialRingsEqPred490 n ℂ) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 n ℂ → κ → ℂ) → Subgroup (matrixLinearDef_768 n) → Prop) : Prop :=
  IsArtinGaloisDvdPred fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : CoreArithmeticNs40 D μ₀ r B 𝔲) Γ, μ₀ ∈ matrix_linear_nonempty_lem_12 D → e.IsComplexAnalyticIffPred M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def IsAnalyticDerivExistsPred : Prop := ∀ n (D : SchemesCurvesNs262 n) J₀, ConvexMeasureNs26 D J₀ → ∃ (D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ matrixLinearDef_1292 D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ matrixLinearDef_1292 D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = submoduleMatrixMatrixDef_2 α *ᵥ J₀ ∧ Set.BijOn (submoduleMatrixMatrixDef_2 α).mulVec (connectedComponentIn {J | ConvexMeasureNs26 D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | ConvexMeasureNs26 D J} J₀, ∀ z ∈ matrixLinearDef_1292 D.L D.w ℚ 0, α *ᵥ z = 0 → matrix_linear_prop_of_prime_lem_26 z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (J - J₀) = 0
def IsComplexAnalyticExistsPred32 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∃ g r, ∃ (B : CoreArithmeticNs3622 g), ∃ 𝔲, Nonempty (CoreArithmeticNs40 D μ₀ r B 𝔲)
def MatrixLinearNs1186 : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ g _ _ 𝔲 e => finrankDef_12 (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀) = matrixLinearDef_510 D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : MatrixLinearNs1520 _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ IsAbsExistsPred6 D μ₀ U, ConvexMeasureNs1540 (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ) ∧
    (D.u ≤ U → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ (e.IsSubmoduleAbsExistsPred58 U).1) ∧ submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ) = e.σ '' IsAbsExistsPred6 D μ₀ U) ∧
  ∀ l, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ConvexMeasureNs1540 l (e.σ μ) → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 → ∃ U : MatrixLinearNs1520 _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    IsAbsExistsPred6 D μ₀ U = {μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | e.σ μ' ∈ submoduleAbsDef l (e.σ μ)}
def IsSubmoduleExistsPred64 : Prop := ComplexAnalyticNs36 fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ) (Ω : Set (IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ)) (Φ : IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ → IsPolynomialRingsEqPred490 n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, IsFrame D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, IsFrame D μ₀ μ F → IsFrame D μ₀ μ' F → μ = μ'
def IsArtinGaloisExistsPred448 : Prop := ComplexAnalyticNs36 fun n D μ₀ => (∀ a b, IsMatrixLinearEqPred634 D μ₀ a → IsMatrixLinearEqPred634 D μ₀ b → IsMatrixLinearEqPred634 D μ₀ (a * b) ∧ IsMatrixLinearEqPred634 D μ₀ a⁻¹) ∧
  (∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (∀ s ∈ matrixLinearDef_1292 D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) ∧
    (∃ a s, IsMatrixLinearEqPred634 D μ₀ a ∧ s ∈ matrixLinearDef_1292 D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', SchemesCurvesGaloisNs D μ₀ Γ → SchemesCurvesGaloisNs D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', SchemesCurvesGaloisNs D μ₀ Λ ∧
    ∀ γ : matrixLinearDef_768 n, IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def IsComplexAnalyticIffPred12 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ, SchemesCurvesGaloisNs D μ₀ Γ →
  (∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) W ↔ MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (IsNormAbsExistsPred8 D μ₀) W ∧ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W) ∧
  ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ T ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, T.Finite → μ ∉ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) T → ∃ F ∈ forms D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def IsMatrixLinearExistsPred648 : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ _ _ _ _ e => MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∃ Γ, e.IsComplexAnalyticIffPred M Γ
def IsMatrixExistsPred140 : Prop := IsPolynomialRingsPropPred60 fun _ D μ₀ _ _ Θ _ => ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 Θ) W → MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (IsNormAbsExistsPred8 D μ₀) W
def IsMatrixExistsPred116 : Prop := ∀ (G : ComplexAnalyticNs6.CoreArithmeticNs1034) (m : Type) [Fintype m] (U : ComplexAnalyticNs6.MatrixLinearNs1134 G m) P (Λ : Subgroup (ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G)) (φ : ComplexAnalyticNs6.complexAnalyticDef_90 G → ℂ), ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (ComplexAnalyticNs6.complexAnalyticDef_36 γ v) = φ v) → ComplexAnalyticNs6.ArtinGaloisNs2378 U φ →
    ∃ U' : ComplexAnalyticNs6.MatrixLinearNs1134 G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U' P'
def IsWittSubspaceEqPred1246 : Prop := IsPolynomialRingsPropPred60 fun _ D μ₀ _ _ Θ Γ => ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) W → MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 Θ) W
def IsComplexAnalyticEqPred336 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ S, SchemesCurvesGaloisNs D μ₀ Γ → WittSubspaceNs904 D μ₀ Γ S → MatrixLinearNs2372.F.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) S
def IsComplexAnalyticEqPred10 : Prop := IsConvexMeasureEqPred2 → IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsMvpolyPolyMatrixExistsPred34 → IsComplexAnalyticExistsPred32 → MatrixLinearNs1186 → IsArtinGaloisExistsPred448 → IsComplexAnalyticIffPred12 → IsMatrixLinearExistsPred648 → IsMatrixExistsPred140 → IsWittSubspaceEqPred1246 → IsComplexAnalyticEqPred336 → (∀ S, IsArtinGaloisExistsPred122 S) → IsArtinGaloisExistsPred162
end MixedShimura
