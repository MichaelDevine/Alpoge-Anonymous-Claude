import Proofs.ConvexMeasure.GAbelianHeightsNs14

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : AbelianHeightsNs14 ι) : AbelianHeightsNs14 ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def matrixLinearDef_900 (g : AbelianHeightsNs14 ι) : AbelianHeightsNs14 ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def WittSubspaceNs1056 (w : ι → ℝ) (l : Submodule ℝ (AbelianHeightsNs14 ι)) : Prop :=
  ∀ X ∈ l, CoreArithmeticNs3500 w X ∧ (∀ t, matrixLinearDef_462 w t * X * matrixLinearDef_462 w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def combinatorics_graph_eq_lem_20 (l : Submodule ℝ (AbelianHeightsNs14 ι)) : Set (AbelianHeightsNs14 ι) := ex '' l
def val_lt_lem_128 (A : AbelianHeightsNs14 ι) (l : Submodule ℝ (AbelianHeightsNs14 ι)) : Submodule ℝ (AbelianHeightsNs14 ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def polynomial_rings_eq_lem_78 (A g : AbelianHeightsNs14 ι) : AbelianHeightsNs14 ι := A * g * A⁻¹
def euclidDef : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] AbelianHeightsNs14 ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def submoduleExpNormDef (l : Submodule ℝ (AbelianHeightsNs14 ι)) : Measure (AbelianHeightsNs14 ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap euclidDef).starProjection u‖ ^ 2))).map
    fun u => euclidDef ((l.comap euclidDef).starProjection u)
def IsIntegralExistsPred (l : Submodule ℝ (AbelianHeightsNs14 ι)) (φ : AbelianHeightsNs14 ι → ENNReal) (g : AbelianHeightsNs14 ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂submoduleExpNormDef l
def core_arithmetic_eq_lem_3926 (k h : Submodule ℝ (AbelianHeightsNs14 ι)) : Submodule ℝ (AbelianHeightsNs14 ι) := k ⊓ ((h.comap euclidDef)ᗮ).map euclidDef
def lo (w : ι → ℝ) : Submodule ℝ (AbelianHeightsNs14 ι) := Submodule.span ℝ {X | CoreArithmeticNs3500 w X}
def matrix_linear_iff_of_submodule_lem_24 (l : Submodule ℝ (AbelianHeightsNs14 ι)) (X : AbelianHeightsNs14 ι) : AbelianHeightsNs14 ι := euclidDef ((l.comap euclidDef).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def tau_2 (w : ι → ℝ) (l : Submodule ℝ (AbelianHeightsNs14 ι)) (g : AbelianHeightsNs14 ι) : AbelianHeightsNs14 ι := Classical.epsilon fun t => t ∈ core_arithmetic_eq_lem_3926 (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def ConvexMeasureNs2172 (f : AbelianHeightsNs14 ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def IsTendstoSubmoduleEqPred (l : ℕ → Submodule ℝ (AbelianHeightsNs14 ι)) (l' : Submodule ℝ (AbelianHeightsNs14 ι)) : Prop := ∀ X, Tendsto (fun n => matrix_linear_iff_of_submodule_lem_24 (l n) X) atTop (𝓝 (matrix_linear_iff_of_submodule_lem_24 l' X))
def CoreArithmeticNs966 (φ : AbelianHeightsNs14 ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def IsTendstoIntegralEqPred (μ : ℕ → Measure (AbelianHeightsNs14 ι)) (μ' : Measure (AbelianHeightsNs14 ι)) : Prop := ∀ φ, CoreArithmeticNs966 φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def ArtinGaloisNs3068 (w : ι → ℝ) (a : ℝ) (X : AbelianHeightsNs14 ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def MatrixLinearNs1280 (w : ι → ℝ) (l : Submodule ℝ (AbelianHeightsNs14 ι)) : Prop := ∀ X ∈ l, ∀ t, matrixLinearDef_462 w t * X * matrixLinearDef_462 w (-t) ∈ l
def LinearRecurrenceNs12 (l : Submodule ℝ (AbelianHeightsNs14 ι)) (m : Measure (AbelianHeightsNs14 ι)) : Prop := m (combinatorics_graph_eq_lem_20 l)ᶜ = 0 ∧ ∀ φ : AbelianHeightsNs14 ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : AbelianHeightsNs14 ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[combinatorics_graph_eq_lem_20 l] 1, φ g = 0

def HasDerivCardStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ CoreArithmeticNs3500 w X) ∧ WittSubspaceNs1056 w (lo w) ∧
  (∀ X, CoreArithmeticNs3500 w X → X ^ Fintype.card ι * X = 0 ∧ CoreArithmeticNs3500 w (ex X - 1) ∧ matrixLinearDef_900 (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, CoreArithmeticNs3500 w (g - 1) → IsUnit g ∧ CoreArithmeticNs3500 w (matrixLinearDef_900 g) ∧ ex (matrixLinearDef_900 g) = g ∧ ∀ g', CoreArithmeticNs3500 w (g' - 1) → CoreArithmeticNs3500 w (g * g' - 1)) ∧
  (∀ A X : AbelianHeightsNs14 ι, IsUnit A → polynomial_rings_eq_lem_78 A (ex X) = ex (polynomial_rings_eq_lem_78 A X) ∧ polynomial_rings_eq_lem_78 A (matrixLinearDef_900 X) = matrixLinearDef_900 (polynomial_rings_eq_lem_78 A X)) ∧ (∀ i j : ι, ConvexMeasureNs2172 (ex · i j) ∧ ConvexMeasureNs2172 (matrixLinearDef_900 · i j)) ∧
  (∀ A l, PolynomialRingsNs64 w A → PolynomialRingsNs64 w A⁻¹ ∧ (∀ t, A * matrixLinearDef_462 w t = matrixLinearDef_462 w t * A) ∧ (WittSubspaceNs1056 w l → WittSubspaceNs1056 w (val_lt_lem_128 A l)))
def TendstoAbsSumStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, CoreArithmeticNs3500 w X ↔ ArtinGaloisNs3068 w c X) ∧
  (∀ a X X' Z Z', CoreArithmeticNs3500 w X → CoreArithmeticNs3500 w X' → CoreArithmeticNs3500 w Z → CoreArithmeticNs3500 w Z' → ArtinGaloisNs3068 w a (X - X') → ArtinGaloisNs3068 w a (Z - Z') →
    ArtinGaloisNs3068 w (a + c) (matrixLinearDef_900 (ex X * ex Z) - X - Z - (matrixLinearDef_900 (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, MatrixLinearNs1280 w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, ArtinGaloisNs3068 w a X → ArtinGaloisNs3068 w a (matrix_linear_iff_of_submodule_lem_24 l X)) ∧
    (∀ X t, matrix_linear_iff_of_submodule_lem_24 l (matrixLinearDef_462 w t * X * matrixLinearDef_462 w (-t)) = matrixLinearDef_462 w t * matrix_linear_iff_of_submodule_lem_24 l X * matrixLinearDef_462 w (-t)) ∧ ∀ k, MatrixLinearNs1280 w k → MatrixLinearNs1280 w (core_arithmetic_eq_lem_3926 k l)
def MeasurableSubmoduleStruct : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def MeasurableSubmoduleStruct2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (AbelianHeightsNs14 ι), submoduleExpNormDef l = (volume : Measure (l.comap euclidDef)).map fun u => euclidDef u.1) ∧
  (∀ h k : Submodule ℝ (AbelianHeightsNs14 ι), h ≤ k → ((submoduleExpNormDef (core_arithmetic_eq_lem_3926 k h)).prod (submoduleExpNormDef h)).map (fun z => z.1 + z.2) = submoduleExpNormDef k ∧ ∀ X, matrix_linear_iff_of_submodule_lem_24 (core_arithmetic_eq_lem_3926 k h) X = matrix_linear_iff_of_submodule_lem_24 k X - matrix_linear_iff_of_submodule_lem_24 h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (AbelianHeightsNs14 ι)), (IsMeasurableSubmoduleEqPred l ↔ ∀ X, Measurable fun y => matrix_linear_iff_of_submodule_lem_24 (l y) X) ∧
    (IsMeasurableSubmoduleEqPred l → (∃ K : Kernel Y (AbelianHeightsNs14 ι), IsSFiniteKernel K ∧ ∀ y, K y = submoduleExpNormDef (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def MatrixLinearStruct48 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (AbelianHeightsNs14 ι → ℝ)) (V : Submonoid (AbelianHeightsNs14 ι)), (∀ f ∈ S, ConvexMeasureNs2172 f) →
  (∀ g, g ∈ V ↔ CoreArithmeticNs3500 w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, matrixLinearDef_462 w t * g * matrixLinearDef_462 w (-t) ∈ V) → ∃ l, WittSubspaceNs1056 w l ∧ combinatorics_graph_eq_lem_20 l = V
def IsMatrixLinearExistsPred648 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (AbelianHeightsNs14 ι)), WittSubspaceNs1056 w l →
  IsClosed (combinatorics_graph_eq_lem_20 l) ∧ ∀ g ∈ combinatorics_graph_eq_lem_20 l, val_lt_lem_128 g l = l ∧ ∀ g' ∈ combinatorics_graph_eq_lem_20 l, g * g' ∈ combinatorics_graph_eq_lem_20 l
def SubmoduleStruct32 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (AbelianHeightsNs14 ι)), WittSubspaceNs1056 w l → (submoduleExpNormDef l).map Neg.neg = submoduleExpNormDef l ∧
  ∀ g ∈ combinatorics_graph_eq_lem_20 l, ((submoduleExpNormDef l).map ex).map (g * ·) = (submoduleExpNormDef l).map ex ∧ ((submoduleExpNormDef l).map ex).map (· * g) = (submoduleExpNormDef l).map ex
def IsMeasurableCardNormExistsPred : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (AbelianHeightsNs14 ι)), WittSubspaceNs1056 w h → WittSubspaceNs1056 w k → h ≤ k →
  ((submoduleExpNormDef (core_arithmetic_eq_lem_3926 k h)).prod (submoduleExpNormDef h)).map (fun z => ex z.1 * ex z.2) = (submoduleExpNormDef k).map ex ∧ ∀ c, MatrixLinearNs1280 w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : AbelianHeightsNs14 ι → AbelianHeightsNs14 ι, (∀ i j, ConvexMeasureNs2172 (θ · i j)) ∧ (∀ g ∈ combinatorics_graph_eq_lem_20 k, θ g ∈ c ∧ ex (-θ g) * g ∈ combinatorics_graph_eq_lem_20 h) ∧ ∀ v ∈ c, ∀ g ∈ combinatorics_graph_eq_lem_20 h, θ (ex v * g) = v
def MvpolyPolyContStruct4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (AbelianHeightsNs14 ι →L[ℝ] AbelianHeightsNs14 ι) → AbelianHeightsNs14 ι → AbelianHeightsNs14 ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : AbelianHeightsNs14 ι →L[ℝ] AbelianHeightsNs14 ι), WittSubspaceNs1056 w l → (∀ X, P X = matrix_linear_iff_of_submodule_lem_24 l X) →
    ∀ g, CoreArithmeticNs3500 w (g - 1) → tau_2 w l g = θ P g ∧ tau_2 w l g ∈ core_arithmetic_eq_lem_3926 (lo w) l ∧ ex (-tau_2 w l g) * g ∈ combinatorics_graph_eq_lem_20 l ∧ (∀ k ∈ combinatorics_graph_eq_lem_20 l, tau_2 w l (g * k) = tau_2 w l g) ∧
      (∀ t, tau_2 w l (matrixLinearDef_462 w t * g * matrixLinearDef_462 w (-t)) = matrixLinearDef_462 w t * tau_2 w l g * matrixLinearDef_462 w (-t)) ∧ (matrixLinearDef_900 g ∈ core_arithmetic_eq_lem_3926 (lo w) l → tau_2 w l g = matrixLinearDef_900 g) ∧
      ∀ m, WittSubspaceNs1056 w m → l ≤ m → g ∈ combinatorics_graph_eq_lem_20 m → tau_2 w l g ∈ m
def MvpolyPolyMatrixStruct36 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : AbelianHeightsNs14 ι → Submodule ℝ (AbelianHeightsNs14 ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (submoduleExpNormDef l).map (polynomial_rings_eq_lem_78 B) = j B l • submoduleExpNormDef (val_lt_lem_128 B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → AbelianHeightsNs14 ι) l, Measurable B → (∀ y, IsUnit (B y)) → IsMeasurableSubmoduleEqPred l → IsMeasurableSubmoduleEqPred (fun y => val_lt_lem_128 (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def ConvexMeasureNs2090 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, WittSubspaceNs1056 w l → ∀ g, CoreArithmeticNs3500 w (g - 1) → IsIntegralExistsPred l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, WittSubspaceNs1056 w (l n)) → WittSubspaceNs1056 w l' → IsTendstoSubmoduleEqPred l l' → CoreArithmeticNs966 φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂submoduleExpNormDef l') (combinatorics_graph_eq_lem_20 (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂submoduleExpNormDef (l n)) (fun g => ∫ X, φ (g * ex X) ∂submoduleExpNormDef l') atTop (combinatorics_graph_eq_lem_20 (lo w))) ∧
  ∀ l, WittSubspaceNs1056 w l → (∃ ρ : AbelianHeightsNs14 ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, CoreArithmeticNs3500 w (g - 1) → IsIntegralExistsPred l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (AbelianHeightsNs14 ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * IsIntegralExistsPred l φ g ∂μ = ∫⁻ g, IsIntegralExistsPred l F g * φ g ∂μ
def AnalyticStruct4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (AbelianHeightsNs14 ι)) (l d : AbelianHeightsNs14 ι → AbelianHeightsNs14 ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : AbelianHeightsNs14 ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, CoreArithmeticNs3500 w (l g - 1) ∧ PolynomialRingsNs64 w (d g) ∧ CoreArithmeticNs3500 (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, CoreArithmeticNs3500 w (a - 1) → PolynomialRingsNs64 w b → CoreArithmeticNs3500 (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def TendstoAbsIntegralStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → AbelianHeightsNs14 ι → ℝ, (∀ i, CoreArithmeticNs966 (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, CoreArithmeticNs966 ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (AbelianHeightsNs14 ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → IsTendstoIntegralEqPred μ μ') ∧
  ∀ μ μ' : Measure (AbelianHeightsNs14 ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def IsMvpolyPolyHasDerivEventuallyPred : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → AbelianHeightsNs14 ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (AbelianHeightsNs14 ι), IsLocallyFiniteMeasure μ → (∀ ξ : AbelianHeightsNs14 ι → AbelianHeightsNs14 ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : AbelianHeightsNs14 ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, CoreArithmeticNs3500 w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def CoeffStruct6 {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def IsSumIffPred26 : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, CoeffStruct6 f D p → CoeffStruct6 f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, CoeffStruct6 f D p) ∧ ((∀ D, CoeffStruct6 f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, CoeffStruct6 f D p → CoeffStruct6 f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def TendstoExpSuppStruct : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, CoeffStruct6 f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def AnalyticSubmoduleStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (AbelianHeightsNs14 ι)) (m : Measure (AbelianHeightsNs14 ι)), WittSubspaceNs1056 w l → LinearRecurrenceNs12 l m →
  (∀ O ∈ 𝓝 (1 : AbelianHeightsNs14 ι), m O ≠ 0) ∧ (∀ f, ConvexMeasureNs2172 f → (∀ᶠ g in 𝓝[combinatorics_graph_eq_lem_20 l] 1, f g = 0) → ∀ g ∈ combinatorics_graph_eq_lem_20 l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : AbelianHeightsNs14 ι), ∀ᶠ g in 𝓝[combinatorics_graph_eq_lem_20 l] 1, ∀ φ : AbelianHeightsNs14 ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, PolynomialRingsNs64 w A → LinearRecurrenceNs12 (val_lt_lem_128 A l) (m.map (polynomial_rings_eq_lem_78 A))

end PolynomialRingsNs2250.G
