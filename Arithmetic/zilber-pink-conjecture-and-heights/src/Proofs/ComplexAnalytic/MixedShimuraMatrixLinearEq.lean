import Proofs.ArtinGalois.MixedShimuraArtinGaloisEq
import Proofs.TensorLiouville.MixedShimuraTensorLiouvilleNs24

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffExistsPred32 AlgebraicNumbers)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace CoreArithmeticNs3622
variable {g r : ℕ} {B : CoreArithmeticNs3622 g}
def matrix_linear_eq_lem_120 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n) (x : B.P r) : B.P r := (MatrixLinearNs2372.arithmeticAction γ.1 x.1, arithmeticAction δ x.2)
def diff_deriv_eq_lem (x : B.P r) : OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (OptimalSubvarieties.matrix_linear_eq_lem_166 x.1) (B.D.co B.D.y₀ x.2)
def deriv_sum_eq_zero_lem (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => diff_deriv_eq_lem (β t)) Δ 0}
def PolynomialRingsNs6 (P : matrixLinearDef_768 B.E.n) (a : B.D.MatrixLinearNs1498) (c : ℝ) (x : B.P r) : Prop := OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c x.1 ∧ x.2 ∈ a.set ∧ B.E.PolynomialRingsNs6 P c (B.IsMatrixLinearLePred x)
def up (B : CoreArithmeticNs3622 g) {E' : PolynomialRingsNs280} {e' : Fin B.CoreArithmeticNs3580.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e') : CoreArithmeticNs3622 g := ⟨B.E, B.CoreArithmeticNs3580, E', B.ρ, B.π, e', B.sum_prod_eq_lem_184, h⟩
def PolynomialRingsNs1906 (l : B.L r) (val_fld_1926 : MatrixLinearNs2372.Lie (g + r)) (t : IsPolynomialRingsEqPred490 B.E.n ℤ) (x : B.P r) (x' : ArtinGaloisNs1088 (g + r) × IsPolynomialRingsEqPred490 B.E.n ℝ) : Prop :=
  ArtinGaloisNs1668 l x ∧ x'.1 ∈ OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 x'.1 ∧ x'.2 ∈ B.E.submoduleAbsDef l.2 (B.IsMatrixLinearLePred x) ∧ MatrixLinearNs806.MatrixLinearNs946 B.E l.2 t x'.2
end CoreArithmeticNs3622
def ArtinGaloisStruct382 (Q : ∀ (g _r : ℕ), CoreArithmeticNs3622 g → Prop) : Prop := ∀ g r B, Q g r B

def IsSubmoduleAbsExistsPred50 : Prop := ∀ g (D : PolynomialRingsNs280), ∃ B : CoreArithmeticNs3622 g, B.D = D
def IsAbsIffPred12 : Prop := MatrixLinearNs806.IsMatrixLinearEqPred320 fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : MatrixLinearNs2372.Lie g, MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, D.submoduleDef_14 (π τ) = (MatrixLinearNs2372.submoduleDef_14 τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : MatrixLinearNs2372.Lie g, MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔥 →
    (MatrixLinearNs2372.ArtinGaloisNs1668 𝔥 τ ↔ D.ArtinGaloisNs1668 (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' MatrixLinearNs2372.submoduleAbsDef 𝔥 τ = D.submoduleAbsDef (𝔥.toSubmodule.comap ρ) (π τ) ∧
      MatrixLinearNs2372.finrankDef_12 𝔥 τ = D.finrankDef_12 (𝔥.toSubmodule.comap ρ) (π τ)
def IsComplexAnalyticExistsPred34 : Prop := ArtinGaloisStruct382 fun g r B => (∀ γ, OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ η, PureShimura.IsMatrixLinearEqPred634 B.E.L B.E.y₀ η ∧
    (MatrixLinearNs2372.TensorLiouvilleNs68 3 (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1) 1 ∨ MatrixLinearNs2372.TensorLiouvilleNs68 3 (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1) (-1) → η ∈ B.E.core_arithmetic_eq_of_matrix_lem_476 3) ∧
    (∀ x ∈ B.X r, matrix_linear_eq_lem_120 γ δ x ∈ B.X r ∧ B.IsMatrixLinearLePred (matrix_linear_eq_lem_120 γ δ x) = arithmeticAction η (B.IsMatrixLinearLePred x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, MatrixLinearNs2372.CoreArithmeticNs3204 (MatrixLinearNs2372.combinatoricsGraphDef_32 γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (submoduleDef_162 η).mulVecLin ∧ (∀ N, MatrixLinearNs466 l N → MatrixLinearNs466 l' N) ∧ ∀ x, ArtinGaloisNs1668 l x → ArtinGaloisNs1668 l' (matrix_linear_eq_lem_120 γ δ x) ∧
        (ConvexMeasureNs1540 l x → ConvexMeasureNs1540 l' (matrix_linear_eq_lem_120 γ δ x)) ∧ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l x = submoduleAbsDef l' (matrix_linear_eq_lem_120 γ δ x) ∧ finrankDef_12 l' (matrix_linear_eq_lem_120 γ δ x) = finrankDef_12 l x ∧
        ∀ 𝔲, l = tensorLiouvilleDef_70 𝔲 x → l' = tensorLiouvilleDef_70 𝔲 (matrix_linear_eq_lem_120 γ δ x)) ∧
  ∀ η ∈ B.E.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r), OptimalSubvarieties.MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ B.X r, B.IsMatrixLinearLePred (matrix_linear_eq_lem_120 γ δ x) = arithmeticAction η (B.IsMatrixLinearLePred x)
def IsComplexAnalyticExistsPred22 : Prop := ArtinGaloisStruct382 fun _ r B => ∃ (c : ℝ) (F : Set (matrixLinearDef_768 B.E.n × B.D.MatrixLinearNs1498)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, OptimalSubvarieties.MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ p ∈ F, PolynomialRingsNs6 p.1 p.2 c (matrix_linear_eq_lem_120 γ δ x)
def IsAbsMemPred24 : Prop := IsArtinGaloisDvdPred fun _ r _ _ B _ _ θ => ∀ W, MatrixLinearNs806.ConvexMeasureGenNs B.E 3 W → MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) {x ∈ B.X r | B.IsMatrixLinearLePred x ∈ W}
def IsWittSubspaceExistsPred40 (S : WittSubspaceNs1120) : Prop := IsArtinGaloisDvdPred2 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', MatrixLinearNs2372.F.ArtinGaloisNs4 (B.X r) θ σ x x') ∧ ∀ x', MatrixLinearNs2372.F.ArtinGaloisNs4 (B.X r) θ σ x x' → ∃ u, (S.C B.E).SchemesCurvesNs244 σ (B.IsMatrixLinearLePred x) (B.IsMatrixLinearLePred x') u

def IsFinrankIffPred4 : Prop := ArtinGaloisStruct382 fun g r B => (∀ 𝔲, OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 → ∀ x ∈ B.X r, ConvexMeasureNs1540 (tensorLiouvilleDef_70 𝔲 x) x ∧ ArtinGaloisNs1668 (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ∧
    finrankDef_12 (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 x) x + MatrixLinearNs2372.sd (OptimalSubvarieties.tau_2 x.1) = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 x.1) x.1 + B.E.sd (B.IsMatrixLinearLePred x)) ∧
  ∀ (l : B.L r) x, (ConvexMeasureNs1540 l x → ArtinGaloisNs1668 l x ∧ ∀ z, z ∈ submoduleAbsDef l x ↔ ConvexMeasureNs1540 l z) ∧ (ArtinGaloisNs1668 l x → x ∈ submoduleAbsDef l x ∧ submoduleAbsDef l x ⊆ B.X r ∧
    (∀ z ∈ submoduleAbsDef l x, ArtinGaloisNs1668 l z ∧ submoduleAbsDef l z = submoduleAbsDef l x ∧ finrankDef_12 l z = finrankDef_12 l x ∧ ∀ 𝔲, OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 →
      finrankDef_12 (tensorLiouvilleDef_70 𝔲 z) z + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 x) x ≤ finrankDef_12 (tensorLiouvilleDef_70 𝔲 x) x + finrankDef_12 l x) ∧
    ∀ k, ArtinGaloisNs1668 k x → ArtinGaloisNs1668 (l ⊓ k) x ∧ submoduleAbsDef (l ⊓ k) x = submoduleAbsDef l x ∩ submoduleAbsDef k x ∧ finrankDef_12 (l ⊓ k) x ≤ finrankDef_12 l x ∧
      (submoduleAbsDef l x ⊆ submoduleAbsDef k x ↔ finrankDef_12 l x ≤ finrankDef_12 (l ⊓ k) x))
def IsAnalyticConvexDetIffPred : Prop := ArtinGaloisStruct382 fun g r B => ∀ (l : B.L r) x, ArtinGaloisNs1668 l x → (∃ (Ω : Set (Fin (finrankDef_12 l x) → ℂ)) (Φ : (Fin (finrankDef_12 l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = submoduleAbsDef l x ∧ AnalyticOnNhd ℂ (fun w => diff_deriv_eq_lem (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => diff_deriv_eq_lem (Φ w)) w)) ∧
    ∃ (Ξ : Fin (finrankDef_12 l x) → ArtinGaloisNs1088 (g + r)) (b : Fin (finrankDef_12 l x) → IsPolynomialRingsEqPred490 B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : ArtinGaloisNs1088 (g + r), k.det ≠ 0 ∧ MatrixLinearNs2372.matrixDef_106 z.1 * k = OptimalSubvarieties.matrixLinearDef_1116 x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (deriv_sum_eq_zero_lem (submoduleAbsDef l x) x) = finrankDef_12 l x ∧ (∀ k, ArtinGaloisNs1668 k x → deriv_sum_eq_zero_lem (submoduleAbsDef (l ⊓ k) x) x = deriv_sum_eq_zero_lem (submoduleAbsDef l x) x ⊓ deriv_sum_eq_zero_lem (submoduleAbsDef k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ submoduleAbsDef l x, eval (diff_deriv_eq_lem z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (diff_deriv_eq_lem x + t • Δ) P) 0 = 0) → Δ ∈ deriv_sum_eq_zero_lem (submoduleAbsDef l x) x
def IsAnalyticEventuallyPred : Prop := ArtinGaloisStruct382 fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => diff_deriv_eq_lem (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, ArtinGaloisNs1668 l x ∧ Z = submoduleAbsDef l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def IsComplexAnalyticExistsPred72 : Prop := ArtinGaloisStruct382 fun g r B => (∀ (l : B.L r) x, ArtinGaloisNs1668 l x → ∃ N, MatrixLinearNs466 l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, PolynomialRingsNs6 P a c x → MatrixLinearNs466 l N → (ConvexMeasureNs1540 l x → l ∈ 𝒩) ∧ (ArtinGaloisNs1668 l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ ArtinGaloisNs1668 l' x ∧
    OptimalSubvarieties.submoduleAbsDef l'.1 x.1 = OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ ∀ 𝔲, OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l'.1)
def IsFinrankLePred80 : Prop := ArtinGaloisStruct382 fun g r B => ∀ (E' : PolynomialRingsNs280) e' (h : MatrixLinearNs806.MatrixLinearStruct24 (E := E') e') (l : B.L r) 𝔮 val_fld_1926 𝔲 val_fld_1400 t (x : B.P r) (x' : (B.up h).P r),
  OptimalSubvarieties.ConvexMeasureNs80 𝔮 l.1 val_fld_1926 val_fld_1400 → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 → PolynomialRingsNs1906 l val_fld_1926 t x x' →
    finrankDef_12 (tensorLiouvilleDef_70 val_fld_1400 x') x' + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 x) x = finrankDef_12 (tensorLiouvilleDef_70 𝔲 x) x + Module.finrank ℚ val_fld_1400 ∧
    B.E.sd x'.2 + B.E.finrankDef_12 (l.2 ⊓ B.E.submoduleDef_14 (B.IsMatrixLinearLePred x)) (B.IsMatrixLinearLePred x) = B.E.sd (B.IsMatrixLinearLePred x) ∧ ∀ x'', PolynomialRingsNs1906 l val_fld_1926 t x x'' → x''.2 = x'.2
def IsComplexAnalyticIffPred4 : Prop := ArtinGaloisStruct382 fun _ r B => ∀ (l : B.L r) x (k : MatrixLinearNs1520 B.D.n), ArtinGaloisNs1668 l x → (∀ a, a ∈ k ↔ MatrixLinearNs806.card_abs_prod_le_lem B.e 0 a ∈ l.2) →
  B.D.ArtinGaloisNs1668 k x.2 ∧ finrankDef_12 l x ≤ OptimalSubvarieties.finrankDef_12 l.1 x.1 + B.D.finrankDef_12 k x.2

def IsWittSubspaceMemPred10 : Prop := IsArtinGaloisDvdPred fun g r M 𝔲 B _ _ θ => ∀ V (Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲) (x : ℂ → B.P r), MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) V → ArtinGaloisNs2220 x →
  (x 0).1 ∈ Z.CoreArithmeticNs16 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, ArtinGaloisNs1668 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 (x 0)) (x 0)) fun t => diff_deriv_eq_lem (x t)) →
    MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V (x 0)
def IsAbsMemPred60 : Prop := IsArtinGaloisDvdPred fun _ r M 𝔲 B _ _ θ => ∀ V, MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) V → ∀ p ∈ V,
  ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V p → OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticMemPred42 𝔲 {T | (T, p.2) ∈ V} p.1
def IsMvpolyPolyCardExistsPred24 : Prop := ArtinGaloisStruct382 fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, PolynomialRingsNs6 P a c p ∧ ConvexMeasureNs1540 (l p) p ∧ MatrixLinearNs466 (l p) N ∧ ∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ submoduleAbsDef (l p') p' ∧ ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, ArtinGaloisNs1668 k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef k p) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (k ⊓ l p') p) fun t => diff_deriv_eq_lem (x t)

def IsWittSubspaceDvdPred (Q : ∀ (g r M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (_ : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  OptimalSubvarieties.PolynomialRingsNs1928 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def IsLogNcardNormLePred : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 h_step_hyp_59978,
  MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯 → MatrixLinearNs2372.F.ArtinGaloisNs80 X' θ' h_step_hyp_59978 → (∃ h_step_hyp_21474, MatrixLinearNs2372.F.ArtinGaloisNs80 (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) h_step_hyp_21474) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (MatrixLinearNs2372.F.Closed2 (X ×ˢ X') (IsMvpolyPolyCoeffExistsPred32 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, OptimalSubvarieties.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def IsWittSubspaceIffPred12 : Prop := IsWittSubspaceDvdPred fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, MatrixLinearNs2372.F.Closed2 (B.X r) (IsMvpolyPolyCoeffExistsPred32 (artin_galois_exists_lem_240 𝒟.θ θ) K) W ↔
      MatrixLinearNs2372.F.Closed2 (B.X r) (IsMvpolyPolyCoeffExistsPred32 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) K) W ∧ ∀ x ∈ W, submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 𝒟.θ θ x) ≤ OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) ∧
      OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) ≤ OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ⊆ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) K x →
        OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) = OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs2372.F.CoreArithmeticNs262 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ x
def IsWittSubspaceEqPred1074 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∀ r (𝔩 : MatrixLinearNs2372.Lie (g + r)) T, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T →
  MatrixLinearNs2372.F.Closed2 (OptimalSubvarieties.absDef_574 g r) (polynomial_rings_iff_lem_218 (OptimalSubvarieties.co M)) (MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔩 T))
def IsCompactClosedAbsExistsPred : Prop := ArtinGaloisStruct382 fun _ r B => ∀ M (l : B.L r) x, 0 < M → ArtinGaloisNs1668 l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 _ r M, ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, Z = matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (submoduleAbsDef l x ∩ K)
def IsWittSubspaceExistsPred286 : Prop := IsWittSubspaceDvdPred fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, ArtinGaloisNs1668 l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ submoduleAbsDef l x, OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) ≤ finrankDef_12 l x
def matrix_linear_eq_lem_1086 : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsAnalyticConvexDetIffPred → IsWittSubspaceIffPred12 → IsCompactClosedAbsExistsPred → IsWittSubspaceExistsPred286 → IsMatrixLinearEqPred1630
def IsAbsMemPred50 : Prop := ArtinGaloisStruct382 fun g r B => ∀ M c 𝒯, OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯 → ∀ (l : B.L r) x, ConvexMeasureNs1540 l x →
  x ∈ closure {z ∈ submoduleAbsDef l x | (∀ c₀ k, OptimalSubvarieties.co M z.1 k / OptimalSubvarieties.co M z.1 c₀ ∈ AlgebraicNumbers) ∧ B.D.CombinatoricsGraphNs366 z.2}
def IsComplexAnalyticLtPred4 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M y, 0 < M → 3 ∣ M → D.CombinatoricsGraphNs366 y → ∀ i j, C.θ M y i / C.θ M y j ∈ AlgebraicNumbers
def IsMatrixLinearEqPred2018 : Prop := IsFinrankExistsPred106 → IsComplexAnalyticExistsPred34 → IsComplexAnalyticExistsPred22 → IsFinrankIffPred4 → IsAnalyticConvexDetIffPred → IsAnalyticEventuallyPred → IsComplexAnalyticExistsPred72 → IsArtinGaloisIffPred40 → IsWittSubspaceIffPred12 → IsMatrixLinearEqPred1630 → IsAbsMemPred50 → IsComplexAnalyticLtPred4 → ∀ S, IsWittSubspaceExistsPred40 S → IsArtinGaloisExistsPred122 S

def CoreArithmeticNs6 {g r : ℕ} (B B' : CoreArithmeticNs3622 g) {E₂ : PolynomialRingsNs280} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : MatrixLinearNs2372.Lie ((g + g) + (r + r))) (G : MatrixLinearNs1520 E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 x.1 x'.1) ∧ E₂.ConvexMeasureNs1540 G (MatrixLinearNs806.card_abs_prod_le_lem e₂ (B.IsMatrixLinearLePred x) (B'.IsMatrixLinearLePred x'))
def MeasurableExpNormStruct : Prop := ∀ g r (B B' : CoreArithmeticNs3622 g) (B₂ : CoreArithmeticNs3622 (g + g)) e (E₂ : PolynomialRingsNs280) e₂, MatrixLinearNs806.MatrixLinearStruct24 (E := B₂.D) e → MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', ArtinGaloisNs1668 k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (OptimalSubvarieties.zmodDef_96 x.1 z.1, MatrixLinearNs806.card_abs_prod_le_lem e x.2 z.2)
    ArtinGaloisNs1668 k₂ (j x') ∧ submoduleAbsDef k₂ (j x') = j '' submoduleAbsDef k x' ∧ finrankDef_12 k₂ (j x') = finrankDef_12 k x') ∧ ∃ c : ℕ,
  ∀ G : MatrixLinearNs1520 E₂.n, ∃ U : MatrixLinearNs1520 B₂.E.n, (∀ N y, E₂.ArtinGaloisNs1668 G y → E₂.SchemesCurvesNs30 G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.SchemesCurvesNs30 U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), ConvexMeasureNs1540 (B := B₂) (𝔥, U) (OptimalSubvarieties.zmodDef_96 x.1 x'.1, MatrixLinearNs806.card_abs_prod_le_lem e x.2 x'.2) ↔ CoreArithmeticNs6 B B' e₂ 𝔥 G x x'
def IsWittSubspaceDvdPred6 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => 3 ∣ M → ∀ r 𝔲 h_step_hyp_2372 (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (h_step_hyp_48896 : OptimalSubvarieties.TensorLiouvilleNs16 g r M h_step_hyp_2372) (B B' : CoreArithmeticNs3622 g) (E₂ : PolynomialRingsNs280) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 B'.D.n ℝ → κ' → ℂ) 𝒯 h_step_hyp_59978 (K : Subfield ℂ),
  MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' h_step_hyp_59978 → AlgebraicNumbers ≤ K → (∀ y, B.D.CombinatoricsGraphNs366 y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.CombinatoricsGraphNs366 y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 Y → ∃ T T', Y = OptimalSubvarieties.zmodDef_96 T T' ∧
    ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g h_step_hyp_2372) T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 Z Z')) →
  MatrixLinearNs2372.F.Closed2 (B.X r ×ˢ B'.X r) (IsMvpolyPolyCoeffExistsPred32 (fun x (i : _ × _) => artin_galois_exists_lem_240 𝒟.θ θ x.1 i.1 * artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ abelian_heights_le_lem_94 M {p.1}, ∃ z' ∈ abelian_heights_le_lem_94 M {p.2}, CoreArithmeticNs6 B B' e₂ 𝔥 G z z'}
def IsPolynomialRingsEqPred1028 : Prop := IsSubmoduleAbsExistsPred50 → IsComplexAnalyticExistsPred34 → IsComplexAnalyticExistsPred22 → IsFinrankIffPred4 → IsAnalyticEventuallyPred → IsArtinGaloisIffPred40 → IsWittSubspaceIffPred12 → IsMatrixLinearEqPred1630 → MeasurableExpNormStruct → IsWittSubspaceMemPred10 → IsMvpolyPolyCardExistsPred24 → IsCardExistsPred104 ∧ IsArtinGaloisEqPred130

structure MatrixLinearNs1568 (g M : ℕ) where
  r : ℕ
  𝔲 : OptimalSubvarieties.Sub r
  𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲
  B : CoreArithmeticNs3622 g
section
variable (S : WittSubspaceNs1120) {g M : ℕ} (a : MatrixLinearNs1568 g M)
abbrev MatrixLinearNs1568.θ := artin_galois_exists_lem_240 a.𝒟.θ ((S.C a.B.D).θ M)
def MatrixLinearNs1568.CoreArithmeticNs90 (c : ℕ) (p : a.B.P a.r) : Prop := OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred482 a.𝔲 c p.1 ∨ H.ConvexMeasurePermNs a.B.D p.2 c
structure CoreArithmeticNs1898 where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : MatrixLinearNs2372.F.ArtinGaloisNs80 (a.B.X a.r) (a.θ S) 𝒯
  spec : MatrixLinearNs2372.F.Spec (a.B.X a.r) (a.θ S) (PolynomialRingsNs272 M a.𝔲) (coreArithmeticDef_62 M a.𝔲) (CoreArithmeticNs2664 M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : MatrixLinearNs2372.F.AbelianHeightsNs6 (a.B.X a.r) (a.θ S) (coreArithmeticDef_62 M a.𝔲) (CoreArithmeticNs2664 M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → MatrixLinearNs2372.F.Closed2 (a.B.X a.r) (IsMvpolyPolyCoeffExistsPred32 (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    MatrixLinearNs2372.F.PolynomialRingsDegreesNs K d (a.θ S p) → ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 (a.B.X a.r) (a.θ S) (coreArithmeticDef_62 M a.𝔲) V p → CoreArithmeticNs2664 M (coreArithmeticDef_62 M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ MatrixLinearNs2372.F.ArtinGaloisNs4 (a.B.X a.r) (a.θ S) σ p p' ∧ a.CoreArithmeticNs90 c p'
variable {S a}
def CoreArithmeticNs1898.coreArithmeticDef_62 (f : CoreArithmeticNs1898 S a) : TensorLiouvilleNs24 := ⟨_, _, _, _, _, _, _, _, _, a.CoreArithmeticNs90, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def IsMatrixLinearEqPred1128 (Q : ∀ (S : WittSubspaceNs1120) (g M : ℕ), (∀ a : MatrixLinearNs1568 g M, CoreArithmeticNs1898 S a) → MatrixLinearNs1568 g M → Prop) : Prop :=
  ∀ (S : WittSubspaceNs1120) g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => 3 ∣ M → ∀ f a, Q S g M f a
def IsWittSubspaceExistsPred98 : Prop := IsMatrixLinearEqPred1128 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, ArtinGaloisNs1668 l x₀ → OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ l.1 →
  ∃ 𝔮 val_fld_1926 val_fld_1400 val_fld_376 t, ∃ (E' : PolynomialRingsNs280), ∃ e', ∃ h : MatrixLinearNs806.MatrixLinearStruct24 (E := E') e', OptimalSubvarieties.ConvexMeasureNs80 𝔮 l.1 val_fld_1926 val_fld_1400 ∧
    (∀ x, ArtinGaloisNs1668 l x → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 ∧ finrankDef_12 l x = finrankDef_12 l x₀ ∧ ∃ x', PolynomialRingsNs1906 l val_fld_1926 t x x') ∧
    ∃ R : (f a).coreArithmeticDef_62.MatrixLinearNs100 (f ⟨a.r, val_fld_1400, val_fld_376, a.B.up h⟩).coreArithmeticDef_62, R.lam + Module.finrank ℚ a.𝔲 = finrankDef_12 l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := a.B.up h) M {p'}, PolynomialRingsNs1906 l val_fld_1926 t x x'
def IsComplexAnalyticEqPred122 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ f a => IsDisjointCardExistsPred (fun a => (f a).coreArithmeticDef_62) a
def IsComplexAnalyticEqPred270 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ f a => MatrixLinearNs1842 (fun a => (f a).coreArithmeticDef_62) a
def IsComplexAnalyticEqPred240 : Prop := IsMatrixLinearEqPred1128 fun _ _ _ f a => MatrixLinearNs1362 (fun a => (f a).coreArithmeticDef_62) a
def IsMvpolyPolyMatrixExistsPred34 : Prop := IsArtinGaloisDvdPred fun _ r M 𝔲 B _ _ θ => MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def IsComplexAnalyticEqPred164 : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsFinrankLePred80 → IsMatrixLinearEqPred1630 → IsMvpolyPolyMatrixExistsPred34 → IsAbsExistsPred78 → IsWittSubspaceExistsPred98 → IsComplexAnalyticEqPred122
def IsComplexAnalyticEqPred284 : Prop := IsFinrankExistsPred106 → IsComplexAnalyticExistsPred34 → IsComplexAnalyticExistsPred22 → IsFinrankIffPred4 → IsComplexAnalyticExistsPred72 → IsFinrankLePred80 → IsMatrixLinearEqPred1630 → (∀ S, IsWittSubspaceExistsPred40 S) → IsWittSubspaceExistsPred98 → IsComplexAnalyticEqPred270
def IsComplexAnalyticEqPred202 : Prop := IsFinrankIffPred4 → IsLogNcardNormLePred → IsWittSubspaceIffPred12 → IsMatrixLinearEqPred1630 → IsComplexAnalyticEqPred240
def IsComplexAnalyticEqPred196 : Prop := IsPolynomialRingsLePred174 → IsMatrixLinearEqPred322 → IsComplexAnalyticEqPred122 → IsComplexAnalyticEqPred270 → IsComplexAnalyticEqPred240 → IsArtinGaloisEqPred1064
end MixedShimura
