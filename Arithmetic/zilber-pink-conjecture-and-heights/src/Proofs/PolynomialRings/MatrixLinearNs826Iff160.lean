import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826
open Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def val_iff_lem_160 (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def idealSubmoduleDef (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (val_iff_lem_160 V) F
def ComplexAnalyticNs134 (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (idealSubmoduleDef V w F p) = idealSubmoduleDef V (w.map τ) F' p'
def CombinatoricsGraphNs812 (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, val_iff_lem_160 V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def ConvexMeasureStruct96 (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure CoreArithmeticNs812 (D : PolynomialRingsNs280) extends ComplexAnalyticNs6.ComplexAnalyticNs30 D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  matrixLinearDef_184 : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D)
def CoreArithmeticNs812.V (x : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def CoreArithmeticNs812.hat (k : ℕ) (f : IsMatrixDetPrimeExistsPred2 D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def CoreArithmeticNs812.IsHasSumEqPred (k : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℂ) (f : IsMatrixDetPrimeExistsPred2 D) : IsMatrixDetPrimeExistsPred2 D := fun y => val_iff_lem_160 K.V (0, x) (K.hat k f) (1, K.cd y)
def CoreArithmeticNs3204.τ (c : CoreArithmeticNs3204 D) (x : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) : ℂ × IsPolynomialRingsEqPred490 D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def CoreArithmeticNs812.G (c : CoreArithmeticNs3204 D) := ComplexAnalyticNs134 K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def CoreArithmeticNs812.J (c : CoreArithmeticNs3204 D) (k : ℕ) (f f' : IsMatrixDetPrimeExistsPred2 D) : Prop := K.G c (K.hat k f) (K.hat k f')
def CoreArithmeticNs812.CombinatoricsGraphNs80 (c : CoreArithmeticNs3204 D) {κ : Type} (k : ℕ) (θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def CoreArithmeticNs812.lam (c : CoreArithmeticNs3204 D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def matrix_linear_eq_lem_120 (h : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := Classical.epsilon (N.IsTensorLiouvilleMemPred2 D h y)
def diff_on_diff_eq_lem_22 (h : CoreArithmeticNs1920 D.n ℂ) (k : ℕ) (f : IsMatrixDetPrimeExistsPred2 D) : IsMatrixDetPrimeExistsPred2 D := fun y => f (matrix_linear_eq_lem_120 D h y) / D.detDef_26 h y ^ k
def polynomialRingsDef_184 {κ : Type} (g : CoreArithmeticNs1920 D.n ℚ) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (i : κ) : ℂ := idealIdealDef D (submoduleMatrixMatrixDef_2 g) k (f · i) y
def coeff_deg_sum_mem_lem (g : CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs1920 D.n ℂ := (submoduleMatrixMatrixDef_2 g).map ofReal
def MatrixLinearNs70 (k : ℕ) (G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.IsNormAbsExistsPred8) ∧ ∀ y ∈ D.X,
  (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * G y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, G (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k • (IsAbsPropPred2 D γ * G y)
def CoreArithmeticNs112 (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def EuclideanPlaneR2 (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℚ) : Prop := PolynomialRingsNs2040 D α ∧ submoduleMatrixMatrixDef_2 α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def IsArtinGaloisEqPred2076 (P : ∀ {D : PolynomialRingsNs280} (_ : CoreArithmeticNs812 D) (_ : ℕ) {r : ℕ}, (IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) K k r θ, ComplexAnalyticNs18 (D := D) 3 k θ → @P D K k r θ

def IsSurjIffPred6 : Prop := ConvexMeasureStruct96 fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ ComplexAnalyticNs134 V σ τ p p' a.1 a.2) ∧
  (∀ a, ComplexAnalyticNs134 V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', ComplexAnalyticNs134 V σ τ p p' F F' → (∀ x, ComplexAnalyticNs134 V σ τ p p' (val_iff_lem_160 V x F) (val_iff_lem_160 V (τ x) F')) ∧
    (F p ≠ 0 → ComplexAnalyticNs134 V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → ComplexAnalyticNs134 V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, val_iff_lem_160 V x a.1 =ᶠ[𝓝 p] b.1 ∧ val_iff_lem_160 V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, ComplexAnalyticNs134 V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → ComplexAnalyticNs134 V (.refl ℂ) τ p p' (F ∘ Φ) F
def IsInfPlaceExistsPred6 : Prop := ConvexMeasureStruct96 fun {_ ι} _ _ V => ∀ p F, CombinatoricsGraphNs812 V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → idealSubmoduleDef V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (idealSubmoduleDef V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def IsPolynomialRingsEqPred1016 : Prop := ∀ D, Nonempty (CoreArithmeticNs812 D)
def IsLogHeightSeparableExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → val_iff_lem_160 K.V x (val_iff_lem_160 K.V z F) p - val_iff_lem_160 K.V z (val_iff_lem_160 K.V x F) p = -val_iff_lem_160 K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.IsNormAbsExistsPred8, K.IsHasSumEqPred k x f ∈ D.IsNormAbsExistsPred8) ∧ ∀ y ∈ D.X, (∀ g, D.detDef_26 g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (IsMatrixLinearEventuallyPred26 D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (IsMatrixLinearEventuallyPred26 D f y → ∀ x,
      val_iff_lem_160 K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.IsHasSumEqPred k x.2 f))
def IsArtinGaloisEqPred1432 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) h, N.MatrixLinearNs34 D h → ∀ y ∈ D.X, ∀ y', N.IsTensorLiouvilleMemPred2 D h y y' → matrix_linear_eq_lem_120 D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.MatrixLinearNs34 D a.1 → N.IsTensorLiouvilleMemPred2 D a.1 a.2 (matrix_linear_eq_lem_120 D a.1 a.2) ∧ matrix_linear_eq_lem_120 D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : CoreArithmeticNs1920 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℝ => D.detDef_26 a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.detDef_26 h y)) ∧
  ∀ k f, IsMatrixLinearEventuallyPred26 D f y' → IsMatrixLinearEventuallyPred26 D (diff_on_diff_eq_lem_22 D h k f) y ∧ ∀ x, K.IsHasSumEqPred k x (diff_on_diff_eq_lem_22 D h k f) y = diff_on_diff_eq_lem_22 D h k (K.IsHasSumEqPred k (h *ᵥ x) f) y
def IsBijIffPred : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) (c : CoreArithmeticNs3204 D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.mvpoly_poly_coeff_ne_zero_lem c.y * ad D.L ℂ x).trace = (D.mvpoly_poly_coeff_ne_zero_lem c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → IsMatrixLinearEventuallyPred26 D f c.y ∧ IsMatrixLinearEventuallyPred26 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.CombinatoricsGraphNs80 c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : CoreArithmeticNs3204 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : CoreArithmeticNs3204 D, d.y = c.y' → ∃ e : CoreArithmeticNs3204 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.IsTensorLiouvilleMemPred2 D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    IsMatrixLinearEventuallyPred26 D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • diff_on_diff_eq_lem_22 D c.h k f') ∧
  ∀ h, N.MatrixLinearNs34 D h → ∀ y ∈ D.X, ∀ y', N.IsTensorLiouvilleMemPred2 D h y y' → ∃ d : CoreArithmeticNs3204 D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def IsPolynomialRingsEventuallyPred8 : Prop := ∀ (D : PolynomialRingsNs280) e, IsSubmoduleEqZeroPred6 D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : CoreArithmeticNs3204 D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → matrix_linear_eq_lem_120 D h y = matrix_linear_eq_lem_120 D h' y ∧ D.detDef_26 h y = D.detDef_26 h' y) ∧
    ∀ h, N.MatrixLinearNs34 D h → (∀ᶠ x in 𝓝[D.X] y, N.IsTensorLiouvilleMemPred2 D h x x) → h * e.map ofReal = e.map ofReal
def IsDiffAnalyticSubmoduleNeZeroPred : Prop := ∀ (D : PolynomialRingsNs280) f, (D.ComplexAnalyticNs154 f ↔ ∀ y ∈ D.X, IsMatrixLinearEventuallyPred26 D f y) ∧ (∀ y ∈ D.X, IsMatrixLinearEventuallyPred26 D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, IsMatrixLinearEventuallyPred26 D f x) ∧ ∀ g, IsMatrixLinearEventuallyPred26 D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, CoreArithmeticNs112 D S → IsPreconnected S → (∀ y ∈ S, IsMatrixLinearEventuallyPred26 D f y ∧ IsMatrixLinearEventuallyPred26 D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def IsMvpolyPolyExistsPred36 : Prop := IsArtinGaloisEqPred2076 fun {D} _ k {r} θ => (∀ j f, (PolynomialRingsNs2058 D (k * j) f → ∀ g, PolynomialRingsNs2040 D g → PolynomialRingsNs2058 D (k * j) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.ComplexAnalyticNs154 f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → PolynomialRingsNs2058 D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → IsMatrixDetPrimeExistsPred2 D), (∀ i, PolynomialRingsNs2058 D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : IsMatrixDetPrimeExistsPred2 D)
    (𝒪 : Finset (matrixLinearDef_768 D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    PolynomialRingsNs2058 D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) ∧ Set.InjOn (CombinatoricsGraphNs1064.idealIdealDef D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j₁) f₁ x = CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ x ∧
      ∀ i, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j i) (f i) x = CombinatoricsGraphNs1064.idealIdealDef D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def IsCoreArithmeticLtPred76 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, MatrixLinearNs70 D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, MatrixLinearNs70 D (k * m) G →
  let H := fun j (f : IsMatrixDetPrimeExistsPred2 D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.IsHasSumEqPred k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.IsHasSumEqPred (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', MatrixLinearNs70 D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def MatrixLinearNs1980 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, PolynomialRingsNs2058 D (k * j) f → CombinatoricsGraphNs812 K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, MatrixLinearNs70 D (k * j) G → ∀ a b, CombinatoricsGraphNs812 K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def IsCardExistsPred114 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) k f, ∀ y ∈ D.X, CombinatoricsGraphNs812 K.V (1, K.cd y) (K.hat k f) → (∀ c : CoreArithmeticNs3204 D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : CoreArithmeticNs3204 D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → CoreArithmeticNs3204 D, (∀ᶠ σ in norm_sum_eq_lem_28, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) norm_sum_eq_lem_28 (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in norm_sum_eq_lem_28, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, IsMatrixLinearEventuallyPred26 D (f' σ) x) ∧ TendstoUniformlyOn f' f norm_sum_eq_lem_28 O
def CoreArithmeticNs812.matrix_norm_sum_eq_lem {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def IsFinrankExistsPred178 : Prop := ∀ (D : PolynomialRingsNs280) (K : CoreArithmeticNs812 D) (c : CoreArithmeticNs3204 D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.matrix_norm_sum_eq_lem p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.matrix_norm_sum_eq_lem · i a) fun p => (c.h⁻¹ * K.matrix_norm_sum_eq_lem p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def IsMatrixLinearEventuallyPred32 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (c : CoreArithmeticNs3204 D) θ' m G (G' : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ) S, MatrixLinearNs70 D (k * m) G → K.CombinatoricsGraphNs80 c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → CoreArithmeticNs112 D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, IsMatrixLinearEventuallyPred26 D (θ' · i) x) ∧ ∀ a b, IsMatrixLinearEventuallyPred26 D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, ConvexMeasureNs1122 (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → ConvexMeasureNs1122 (θ' x) (c.σ ∘ θ y) → ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.CombinatoricsGraphNs80 d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def IsPolyEqPred8 : Prop := IsArtinGaloisEqPred2076 fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def MatrixStruct100 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ e (c d : CoreArithmeticNs3204 D) θ', IsSubmoduleEqZeroPred6 D e → K.CombinatoricsGraphNs80 c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.CombinatoricsGraphNs80 d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, d.y = arithmeticAction β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * IsAbsPropPred2 D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (CombinatoricsGraphNs1064.idealIdealDef D β (k * j) f) f'
def ArtinGaloisNs1958 {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (k : ℕ) {r : ℕ} (θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (d : CoreArithmeticNs3204 D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.CombinatoricsGraphNs80 d k θ θ'
def IsPolynomialRingsExistsPred372 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (c : CoreArithmeticNs3204 D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → IsMatrixDetPrimeExistsPred2 D), CoreArithmeticNs112 D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, ArtinGaloisNs1958 K k θ θ' c.σ x d) → c.y' ∈ S → K.CombinatoricsGraphNs80 c k θ θ' → (∀ i, PolynomialRingsNs2058 D (k * j i) (f i)) →
  ∃ f' : ι → IsMatrixDetPrimeExistsPred2 D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, ArtinGaloisNs1958 K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def IsPolynomialRingsExistsPred70 : Prop := IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, ArtinGaloisNs1958 K k θ θ' σ x d) → ∀ x d x' d',
  ArtinGaloisNs1958 K k θ θ' σ x d → ArtinGaloisNs1958 K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end PureShimura.MatrixLinearNs826
