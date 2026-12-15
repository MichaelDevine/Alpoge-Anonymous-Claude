import Proofs.PolynomialRings.AbelianHeightsNs314MvpolyPolyIdeal
import Proofs.MatrixLinear.KDeriv8
import Proofs.ConvexMeasure.ZConvexMeasureExists

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial PolynomialRingsNs2250.K ArtinGaloisNs3042
open scoped NNReal ENNReal
open Function (Injective update)
open PolynomialRingsNs1148.AbelianHeightsNs314 (IsMvpolyPolyIdealLePred6 CoreArithmeticNs2796 CombinatoricsGraphNs1064)
open WittSubspaceNs368.ConvexMeasureGenNs (E PolynomialRingsNs712 cone_2)

section IsCombinatoricsGraphIffPred16
variable {ι : Type} [Fintype ι] {k : ℕ}
def ConvexMeasureNs106 (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ IsMvpolyPolyIdealLePred6 p | eval x σ ≠ 0}
def ArtinGaloisMemNs (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def IsTensorLiouvilleLtPred (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def CoreArithmeticNs812 (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := WittSubspaceNs114 D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, ArtinGaloisMemNs Z P → ArtinGaloisMemNs (γ '' D) P
def MatrixLinearNs1324 (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * norm_ne_zero_of_deriv_inj_lem x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, CoreArithmeticNs186 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, WittSubspaceNs114 D γ Z → PolynomialRingsNs402 D (u ∘ γ) (w · ∘ γ)
def IsMeasurableAbsEqZeroPred2 (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, ArtinGaloisMemNs Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, CoreArithmeticNs812 Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = matrix_eq_lem_2602 D (u · ∘ γ) A
def MatrixLinearSizeNs (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (IsMeasurableAbsEqZeroPred2 Z u)
def CombinatoricsGraphNs470 {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, ArtinGaloisMemNs Z' P → ArtinGaloisMemNs (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def norm_sum_eq_lem_28 (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def idealIdealDef (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ IsMvpolyPolyIdealLePred6 p | x o = 1}
def CoreArithmeticNs4006 (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end IsCombinatoricsGraphIffPred16
def ConvexMeasureStruct96 (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), ConvexMeasureNs106 k Z → P k Z

def IsConvexMeasureIffPred6 : Prop := (ConvexMeasureStruct96 fun {ι _} k Z => (∀ P, ArtinGaloisMemNs Z P → ConvexMeasureNs106 k (IsTensorLiouvilleLtPred Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ IsMvpolyPolyIdealLePred6 p ∧ CoreArithmeticNs2796 p ⊥ (ev (μ := Fin k) y) N w ∧
    ArtinGaloisMemNs Z (bind₁ y w) ∧ IsTensorLiouvilleLtPred (IsMvpolyPolyIdealLePred6 p) (bind₁ y w) ⊆ Z ∧ (∀ P, ArtinGaloisMemNs Z P ↔ P ∉ p) ∧ ∀ x ∈ IsMvpolyPolyIdealLePred6 p, norm_ne_zero_of_deriv_inj_lem x ≤ C * norm_ne_zero_of_deriv_inj_lem (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), CoreArithmeticNs4006 r p o → ConvexMeasureNs106 r (idealIdealDef p o) ∧ ∀ m P, P.IsHomogeneous m → (ArtinGaloisMemNs (idealIdealDef p o) P ↔ P ∉ p)
def IsConvexMeasureExistsPred152 : Prop := ConvexMeasureStruct96 fun _ Z => ∀ P, ArtinGaloisMemNs Z P → Z ⊆ closure (IsTensorLiouvilleLtPred Z P) ∧ ∃ w, ArtinGaloisMemNs Z w ∧ P ∣ w ∧ IsPreconnected (IsTensorLiouvilleLtPred Z w)
def MvpolyPolyTendstoStruct : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), MatrixLinearNs1324 Z u → MatrixLinearNs1324 Z v → MatrixLinearNs1324 Z (fun x => u x + c * v x + a) ∧ MatrixLinearNs1324 Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → MatrixLinearNs1324 Z (mvpolyPolyDef_42 ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, MatrixLinearNs1324 Z (u l) ∧ CoreArithmeticNs186 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, WittSubspaceNs114 D γ Z → MatrixLinearNs812 D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → MatrixLinearNs1324 Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, WittSubspaceNs114 D γ Z → ConvexMeasureSitesNs2 D (u · ∘ γ)
def IsMeasurableAbsEqZeroPred : Prop := ConvexMeasureStruct96 fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → IsMeasurableAbsEqZeroPred2 Z u (MatrixLinearSizeNs Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → ArtinGaloisMemNs Z Q → m Zᶜ = 0 →
  (∀ P, ArtinGaloisMemNs Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, CoreArithmeticNs812 Z D γ → MapsTo γ D (IsTensorLiouvilleLtPred O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def IsCompactPrimeSubsetPred : Prop := ConvexMeasureStruct96 fun {ι _} k Z => ∀ p y N w, p.IsPrime → CoreArithmeticNs2796 p ⊥ (ev (μ := Fin k) y) N w → Z = IsTensorLiouvilleLtPred (IsMvpolyPolyIdealLePred6 p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, MatrixLinearNs1324 Z (u i) ∧ MatrixLinearNs1324 Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → MatrixLinearSizeNs Z u K = MatrixLinearSizeNs Z u' K
def IsConvexMeasureExistsPred42 : Prop := ConvexMeasureStruct96 fun k Z => ∀ u u' : Fin k → _, (∀ i, MatrixLinearNs1324 Z (u i) ∧ MatrixLinearNs1324 Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  MatrixLinearSizeNs Z u univ ≤ MatrixLinearSizeNs Z u' univ ∧ MatrixLinearSizeNs Z u' univ ≠ ⊤
def ArtinGaloisNs3102 : Prop := ConvexMeasureStruct96 fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), MatrixLinearNs1324 Z u → MatrixLinearNs1324 Z u' → MatrixLinearNs1324 Z a → MatrixLinearNs1324 Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (MatrixLinearSizeNs Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (MatrixLinearSizeNs Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (MatrixLinearSizeNs Z fun _ : Fin k => u').real univ
def MvpolyPolyMatrixStruct36 : Prop := ConvexMeasureStruct96 fun k Z => ConvexMeasureStruct96 fun j Z' => ∀ π, CombinatoricsGraphNs470 Z π Z' → (∀ (D : Set (E k)) γ, CoreArithmeticNs812 Z D γ → (∀ z ∈ D, artinGaloisDef_56 (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, artinGaloisDef_56 (π ∘ γ) z = j) ∧
  (j = k → (∀ P, ArtinGaloisMemNs Z P → ∃ Q, ArtinGaloisMemNs Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ ArtinGaloisMemNs Z' Q ∧ ∀ y ∈ IsTensorLiouvilleLtPred Z' Q, {x ∈ Z | π x = y}.encard = N)
def IsMeasurableAbsSumMemPred : Prop := ConvexMeasureStruct96 fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), ConvexMeasureNs106 k Z' → CombinatoricsGraphNs470 Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂MatrixLinearSizeNs Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂MatrixLinearSizeNs Z' u
def MatrixStruct18 : Prop := ConvexMeasureStruct96 fun k Z => ConvexMeasureStruct96 fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), ConvexMeasureNs106 k Z₀ → CombinatoricsGraphNs470 Z π Z' → CombinatoricsGraphNs470 Z π₀ Z₀ →
  (MatrixLinearSizeNs Z (fun i => if i ∈ s then norm_ne_zero_of_deriv_inj_lem ∘ π else norm_ne_zero_of_deriv_inj_lem ∘ π₀) = 0 ↔ j < s.card)
def IsIdealEqPred22 : Prop := ∀ (T : WittSubspaceNs1120 ℂ) G, PolynomialRingsNs712 T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (cone_2 T) → MatrixLinearNs1324 Z (G ∘ ev q)

variable (S : WittSubspaceNs1120 ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def core_arithmetic_le_lem_90 (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (MatrixLinearSizeNs (idealIdealDef p o) (fun _ : Fin r => G) univ)⁻¹ • MatrixLinearSizeNs (idealIdealDef p o) fun _ : Fin r => G
def polynomial_rings_eq_lem_74 (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := norm_sum_eq_lem_28 o (S.matrix_linear_exists_lem_20^[n] x)
def IsIdealSumIdealExistsPred2 (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  IsTendstoIntegralEqPred univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (core_arithmetic_le_lem_90 S G o r p).map (polynomial_rings_eq_lem_74 S o n)) (core_arithmetic_le_lem_90 S G o (S.n - 1) S.I)
def CoreArithmeticStepNs2 {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := CombinatoricsGraphNs1064 s c e ∧
  ∀ w ∈ ball c e, s w ∈ idealIdealDef p o ∧ polynomial_rings_eq_lem_74 S o n (s w) o = 1 ∧ l (polynomial_rings_eq_lem_74 S o n (s w)) = w ∧ ‖polynomial_rings_eq_lem_74 S o n (s w)‖ ≤ C
def CoreArithmeticNs3092 : Prop := ∀ (S : WittSubspaceNs1120 ℂ) G o r p, PolynomialRingsNs712 S G → S.I ≤ p → CoreArithmeticNs4006 r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ idealIdealDef p o | polynomial_rings_eq_lem_74 S o n x o = 1 ∧ l (polynomial_rings_eq_lem_74 S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (core_arithmetic_le_lem_90 S G o r p).real {x | polynomial_rings_eq_lem_74 S o n x o = 1 ∧ ‖polynomial_rings_eq_lem_74 S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, CoreArithmeticStepNs2 S o p n l (l (polynomial_rings_eq_lem_74 S o n x)) e C s ∧ s (l (polynomial_rings_eq_lem_74 S o n x)) = x} ≤ ε
def IsConvexMeasureExistsPred102 : Prop := ∀ (S : WittSubspaceNs1120 ℂ) o r p, S.I ≤ p → CoreArithmeticNs4006 r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ CoreArithmeticNs2796 p ⊥ (fun x => (Fin.cons (S.matrix_linear_exists_lem_20^[n] x o) (g (S.matrix_linear_exists_lem_20^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ IsMvpolyPolyIdealLePred6 p, S.matrix_linear_exists_lem_20^[n] x o = 0 → g (S.matrix_linear_exists_lem_20^[n] x) ∘ φ = 0 → x = 0
def IsAnalyticDerivExistsPred : Prop := ConvexMeasureStruct96 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → ArtinGaloisMemNs Z b →
  CombinatoricsGraphNs470 (IsTensorLiouvilleLtPred Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, ArtinGaloisMemNs Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ CoreArithmeticNs1746 : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (CoreArithmeticNs1746 v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ IsTensorLiouvilleLtPred Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (CoreArithmeticNs1746 v P)
def IsAnalyticNormExistsPred4 : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def sumDef_528 {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def IsMatrixExistsPred210 : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (sumDef_528 φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖sumDef_528 φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖sumDef_528 φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖sumDef_528 φ c v j‖ ≤ t ^ j) → ∃ ψ, CombinatoricsGraphNs1064 ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def MatrixLinearNs466 {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖sumDef_528 (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def core_arithmetic_eq_lem_856 {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def IsSumIffPred26 : Prop := ConvexMeasureStruct96 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  ArtinGaloisMemNs Z b → CombinatoricsGraphNs470 (IsTensorLiouvilleLtPred Z b) (core_arithmetic_eq_lem_856 (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), ArtinGaloisMemNs Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, MatrixLinearNs1324 (IsTensorLiouvilleLtPred Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ IsTensorLiouvilleLtPred Z δ, A J x ≤ c * m * norm_ne_zero_of_deriv_inj_lem x + C) ∧ ∀ x ∈ IsTensorLiouvilleLtPred Z δ, ∀ t ≥ (1 : ℝ),
      (MatrixLinearNs466 Z (core_arithmetic_eq_lem_856 (q ∘ φ) b) (fun x => Sum.elim x (core_arithmetic_eq_lem_856 q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → MatrixLinearNs466 Z (core_arithmetic_eq_lem_856 (q ∘ φ) b) (fun x => Sum.elim x (core_arithmetic_eq_lem_856 q b x)) t x)
def PolynomialRingsNs1444 : Prop := ConvexMeasureStruct96 fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (MatrixLinearSizeNs Z fun _ : Fin k => norm_ne_zero_of_deriv_inj_lem ∘ core_arithmetic_eq_lem_856 q b) ≤ ∑ φ : Fin k ↪ μ, MatrixLinearSizeNs Z fun i x => ‖core_arithmetic_eq_lem_856 q b x (φ i)‖ ^ 2
def NcardNormAbsStruct : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), CoreArithmeticNs4006 r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → CoreArithmeticNs2796 p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → CombinatoricsGraphNs470 (IsTensorLiouvilleLtPred (idealIdealDef p o) b) (core_arithmetic_eq_lem_856 (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ IsTensorLiouvilleLtPred (idealIdealDef p o) b | core_arithmetic_eq_lem_856 (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ IsTensorLiouvilleLtPred (idealIdealDef p o) b | core_arithmetic_eq_lem_856 (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖core_arithmetic_eq_lem_856 q b x‖ ≤ R ∧
      ¬ MatrixLinearNs466 (idealIdealDef p o) (core_arithmetic_eq_lem_856 (q ∘ φ) b) (fun x => Sum.elim x (core_arithmetic_eq_lem_856 q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def IsConvexMeasureEqPred166 : Prop := IsMatrixLinearNeZeroPred4 → IsMatrixLinearSubsetPred4 → IsAnalyticMatrixLogIffPred → IsConvexMeasureIffPred6 → MvpolyPolyTendstoStruct → IsMeasurableAbsEqZeroPred → IsConvexMeasureExistsPred42 → ArtinGaloisNs3102 → IsMeasurableAbsSumMemPred → MatrixStruct18 → IsIdealEqPred22 → IsConvexMeasureExistsPred102 → IsMatrixExistsPred210 → IsSumIffPred26 → PolynomialRingsNs1444 → NcardNormAbsStruct → CoreArithmeticNs3092

def MatrixLinearNs2462 : Prop := ∀ (S : WittSubspaceNs1120 ℂ) G o, PolynomialRingsNs712 S G → X o ∉ S.I → MeasurePreserving (polynomial_rings_eq_lem_74 S o 1) (core_arithmetic_le_lem_90 S G o (S.n - 1) S.I) (core_arithmetic_le_lem_90 S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (core_arithmetic_le_lem_90 S G o (S.n - 1) S.I) ∧ ∀ N e, PolynomialRingsNs1148.AbelianHeightsNs314.ConvexMeasureNs1758 S N e → N = S.d ^ S.n
def IsNormExistsPred42 : Prop := PolynomialRingsNs1148.AbelianHeightsNs314.IsSubmodulePropPred4 fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, PolynomialRingsNs1148.AbelianHeightsNs314.CoreArithmeticNs812 S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ PolynomialRingsNs1148.AbelianHeightsNs314.CoreArithmeticNs3758 S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.matrix_linear_exists_lem_20^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.matrix_linear_exists_lem_20^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.matrix_linear_exists_lem_20^[k] (σ j z) - S.matrix_linear_exists_lem_20^[k] (σ j a)‖ ≤ ε)

end PolynomialRingsNs2250.Z
