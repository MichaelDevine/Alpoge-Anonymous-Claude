import Proofs.Measure.MeasurableMeasureIntegrable13

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : AuxNs196 ι) : AuxNs196 ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def aux_sym_6360 (g : AuxNs196 ι) : AuxNs196 ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def aux_sym_9507 (w : ι → ℝ) (l : Submodule ℝ (AuxNs196 ι)) : Prop :=
  ∀ X ∈ l, aux_sym_9554 w X ∧ (∀ t, auxDef_4147 w t * X * auxDef_4147 w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def aux_sym_175 (l : Submodule ℝ (AuxNs196 ι)) : Set (AuxNs196 ι) := ex '' l
def aux_sym_4629 (A : AuxNs196 ι) (l : Submodule ℝ (AuxNs196 ι)) : Submodule ℝ (AuxNs196 ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def aux_decl_314 (A g : AuxNs196 ι) : AuxNs196 ι := A * g * A⁻¹
def aux_decl_419 : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] AuxNs196 ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def aux_decl_603 (l : Submodule ℝ (AuxNs196 ι)) : Measure (AuxNs196 ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap aux_decl_419).starProjection u‖ ^ 2))).map
    fun u => aux_decl_419 ((l.comap aux_decl_419).starProjection u)
def aux_sym_7835 (l : Submodule ℝ (AuxNs196 ι)) (φ : AuxNs196 ι → ENNReal) (g : AuxNs196 ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂aux_decl_603 l
def aux_sym_1860 (k h : Submodule ℝ (AuxNs196 ι)) : Submodule ℝ (AuxNs196 ι) := k ⊓ ((h.comap aux_decl_419)ᗮ).map aux_decl_419
def lo (w : ι → ℝ) : Submodule ℝ (AuxNs196 ι) := Submodule.span ℝ {X | aux_sym_9554 w X}
def aux_sym_3763 (l : Submodule ℝ (AuxNs196 ι)) (X : AuxNs196 ι) : AuxNs196 ι := aux_decl_419 ((l.comap aux_decl_419).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def aux_sym_358 (w : ι → ℝ) (l : Submodule ℝ (AuxNs196 ι)) (g : AuxNs196 ι) : AuxNs196 ι := Classical.epsilon fun t => t ∈ aux_sym_1860 (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def AuxNs6722 (f : AuxNs196 ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def submoduleTendstoNhdsDef (l : ℕ → Submodule ℝ (AuxNs196 ι)) (l' : Submodule ℝ (AuxNs196 ι)) : Prop := ∀ X, Tendsto (fun n => aux_sym_3763 (l n) X) atTop (𝓝 (aux_sym_3763 l' X))
def aux_sym_2428 (φ : AuxNs196 ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def measureIntegralTendstoDef (μ : ℕ → Measure (AuxNs196 ι)) (μ' : Measure (AuxNs196 ι)) : Prop := ∀ φ, aux_sym_2428 φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def aux_sym_10637 (w : ι → ℝ) (a : ℝ) (X : AuxNs196 ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def AuxNs3239 (w : ι → ℝ) (l : Submodule ℝ (AuxNs196 ι)) : Prop := ∀ X ∈ l, ∀ t, auxDef_4147 w t * X * auxDef_4147 w (-t) ∈ l
def AuxNs534 (l : Submodule ℝ (AuxNs196 ι)) (m : Measure (AuxNs196 ι)) : Prop := m (aux_sym_175 l)ᶜ = 0 ∧ ∀ φ : AuxNs196 ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : AuxNs196 ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[aux_sym_175 l] 1, φ g = 0

def derivCardDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ aux_sym_9554 w X) ∧ aux_sym_9507 w (lo w) ∧
  (∀ X, aux_sym_9554 w X → X ^ Fintype.card ι * X = 0 ∧ aux_sym_9554 w (ex X - 1) ∧ aux_sym_6360 (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, aux_sym_9554 w (g - 1) → IsUnit g ∧ aux_sym_9554 w (aux_sym_6360 g) ∧ ex (aux_sym_6360 g) = g ∧ ∀ g', aux_sym_9554 w (g' - 1) → aux_sym_9554 w (g * g' - 1)) ∧
  (∀ A X : AuxNs196 ι, IsUnit A → aux_decl_314 A (ex X) = ex (aux_decl_314 A X) ∧ aux_decl_314 A (aux_sym_6360 X) = aux_sym_6360 (aux_decl_314 A X)) ∧ (∀ i j : ι, AuxNs6722 (ex · i j) ∧ AuxNs6722 (aux_sym_6360 · i j)) ∧
  (∀ A l, aux_sym_235 w A → aux_sym_235 w A⁻¹ ∧ (∀ t, A * auxDef_4147 w t = auxDef_4147 w t * A) ∧ (aux_sym_9507 w l → aux_sym_9507 w (aux_sym_4629 A l)))
def auxDef_6181 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, aux_sym_9554 w X ↔ aux_sym_10637 w c X) ∧
  (∀ a X X' Z Z', aux_sym_9554 w X → aux_sym_9554 w X' → aux_sym_9554 w Z → aux_sym_9554 w Z' → aux_sym_10637 w a (X - X') → aux_sym_10637 w a (Z - Z') →
    aux_sym_10637 w (a + c) (aux_sym_6360 (ex X * ex Z) - X - Z - (aux_sym_6360 (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, AuxNs3239 w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, aux_sym_10637 w a X → aux_sym_10637 w a (aux_sym_3763 l X)) ∧
    (∀ X t, aux_sym_3763 l (auxDef_4147 w t * X * auxDef_4147 w (-t)) = auxDef_4147 w t * aux_sym_3763 l X * auxDef_4147 w (-t)) ∧ ∀ k, AuxNs3239 w k → AuxNs3239 w (aux_sym_1860 k l)
def normDef_20 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def measurableMeasureFinrankDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (AuxNs196 ι), aux_decl_603 l = (volume : Measure (l.comap aux_decl_419)).map fun u => aux_decl_419 u.1) ∧
  (∀ h k : Submodule ℝ (AuxNs196 ι), h ≤ k → ((aux_decl_603 (aux_sym_1860 k h)).prod (aux_decl_603 h)).map (fun z => z.1 + z.2) = aux_decl_603 k ∧ ∀ X, aux_sym_3763 (aux_sym_1860 k h) X = aux_sym_3763 k X - aux_sym_3763 h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (AuxNs196 ι)), (measurableSubmoduleNormDef l ↔ ∀ X, Measurable fun y => aux_sym_3763 (l y) X) ∧
    (measurableSubmoduleNormDef l → (∃ K : Kernel Y (AuxNs196 ι), IsSFiniteKernel K ∧ ∀ y, K y = aux_decl_603 (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def submonoidDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (AuxNs196 ι → ℝ)) (V : Submonoid (AuxNs196 ι)), (∀ f ∈ S, AuxNs6722 f) →
  (∀ g, g ∈ V ↔ aux_sym_9554 w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, auxDef_4147 w t * g * auxDef_4147 w (-t) ∈ V) → ∃ l, aux_sym_9507 w l ∧ aux_sym_175 l = V
def auxDef_14198 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (AuxNs196 ι)), aux_sym_9507 w l →
  IsClosed (aux_sym_175 l) ∧ ∀ g ∈ aux_sym_175 l, aux_sym_4629 g l = l ∧ ∀ g' ∈ aux_sym_175 l, g * g' ∈ aux_sym_175 l
def auxDef_4686 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (AuxNs196 ι)), aux_sym_9507 w l → (aux_decl_603 l).map Neg.neg = aux_decl_603 l ∧
  ∀ g ∈ aux_sym_175 l, ((aux_decl_603 l).map ex).map (g * ·) = (aux_decl_603 l).map ex ∧ ((aux_decl_603 l).map ex).map (· * g) = (aux_decl_603 l).map ex
def auxDef_8360 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (AuxNs196 ι)), aux_sym_9507 w h → aux_sym_9507 w k → h ≤ k →
  ((aux_decl_603 (aux_sym_1860 k h)).prod (aux_decl_603 h)).map (fun z => ex z.1 * ex z.2) = (aux_decl_603 k).map ex ∧ ∀ c, AuxNs3239 w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : AuxNs196 ι → AuxNs196 ι, (∀ i j, AuxNs6722 (θ · i j)) ∧ (∀ g ∈ aux_sym_175 k, θ g ∈ c ∧ ex (-θ g) * g ∈ aux_sym_175 h) ∧ ∀ v ∈ c, ∀ g ∈ aux_sym_175 h, θ (ex v * g) = v
def auxDef_8584 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (AuxNs196 ι →L[ℝ] AuxNs196 ι) → AuxNs196 ι → AuxNs196 ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : AuxNs196 ι →L[ℝ] AuxNs196 ι), aux_sym_9507 w l → (∀ X, P X = aux_sym_3763 l X) →
    ∀ g, aux_sym_9554 w (g - 1) → aux_sym_358 w l g = θ P g ∧ aux_sym_358 w l g ∈ aux_sym_1860 (lo w) l ∧ ex (-aux_sym_358 w l g) * g ∈ aux_sym_175 l ∧ (∀ k ∈ aux_sym_175 l, aux_sym_358 w l (g * k) = aux_sym_358 w l g) ∧
      (∀ t, aux_sym_358 w l (auxDef_4147 w t * g * auxDef_4147 w (-t)) = auxDef_4147 w t * aux_sym_358 w l g * auxDef_4147 w (-t)) ∧ (aux_sym_6360 g ∈ aux_sym_1860 (lo w) l → aux_sym_358 w l g = aux_sym_6360 g) ∧
      ∀ m, aux_sym_9507 w m → l ≤ m → g ∈ aux_sym_175 m → aux_sym_358 w l g ∈ m
def auxDef_6107 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : AuxNs196 ι → Submodule ℝ (AuxNs196 ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (aux_decl_603 l).map (aux_decl_314 B) = j B l • aux_decl_603 (aux_sym_4629 B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → AuxNs196 ι) l, Measurable B → (∀ y, IsUnit (B y)) → measurableSubmoduleNormDef l → measurableSubmoduleNormDef (fun y => aux_sym_4629 (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def aux_sym_10360 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, aux_sym_9507 w l → ∀ g, aux_sym_9554 w (g - 1) → aux_sym_7835 l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, aux_sym_9507 w (l n)) → aux_sym_9507 w l' → submoduleTendstoNhdsDef l l' → aux_sym_2428 φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂aux_decl_603 l') (aux_sym_175 (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂aux_decl_603 (l n)) (fun g => ∫ X, φ (g * ex X) ∂aux_decl_603 l') atTop (aux_sym_175 (lo w))) ∧
  ∀ l, aux_sym_9507 w l → (∃ ρ : AuxNs196 ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, aux_sym_9554 w (g - 1) → aux_sym_7835 l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (AuxNs196 ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * aux_sym_7835 l φ g ∂μ = ∫⁻ g, aux_sym_7835 l F g * φ g ∂μ
def auxDef_11396 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (AuxNs196 ι)) (l d : AuxNs196 ι → AuxNs196 ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : AuxNs196 ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, aux_sym_9554 w (l g - 1) ∧ aux_sym_235 w (d g) ∧ aux_sym_9554 (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, aux_sym_9554 w (a - 1) → aux_sym_235 w b → aux_sym_9554 (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def measureIntegralTendstoDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → AuxNs196 ι → ℝ, (∀ i, aux_sym_2428 (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, aux_sym_2428 ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (AuxNs196 ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → measureIntegralTendstoDef μ μ') ∧
  ∀ μ μ' : Measure (AuxNs196 ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def derivDef_6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → AuxNs196 ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (AuxNs196 ι), IsLocallyFiniteMeasure μ → (∀ ξ : AuxNs196 ι → AuxNs196 ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : AuxNs196 ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, aux_sym_9554 w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def aux_decl_553 {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def auxDef_11301 : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, aux_decl_553 f D p → aux_decl_553 f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, aux_decl_553 f D p) ∧ ((∀ D, aux_decl_553 f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, aux_decl_553 f D p → aux_decl_553 f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def analyticTendstoNhdsDef : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, aux_decl_553 f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def auxDef_191 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (AuxNs196 ι)) (m : Measure (AuxNs196 ι)), aux_sym_9507 w l → AuxNs534 l m →
  (∀ O ∈ 𝓝 (1 : AuxNs196 ι), m O ≠ 0) ∧ (∀ f, AuxNs6722 f → (∀ᶠ g in 𝓝[aux_sym_175 l] 1, f g = 0) → ∀ g ∈ aux_sym_175 l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : AuxNs196 ι), ∀ᶠ g in 𝓝[aux_sym_175 l] 1, ∀ φ : AuxNs196 ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, aux_sym_235 w A → AuxNs534 (aux_sym_4629 A l) (m.map (aux_decl_314 A))

end aux_sym_10601.G
