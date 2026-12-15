import Proofs.ConvexMeasure.CoreArithmeticNs3214ComplexAnalyticNs64

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

def IsDiffSumEventuallyPred : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G => (∀ (g : E n → CoreArithmeticNs1920 n) θ y₀, IsConvexMeasureEventuallyPred24 g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.IsConvexMeasureEqPred148 (fun z => G.e (∑ j, θ z j • mvpoly_poly_tot_deg_le_lem_236 j) (f z)) y + G.e (∑ j, θ y j • mvpoly_poly_tot_deg_le_lem_236 j) (G.IsConvexMeasureEqPred148 f y) = I • G.L (g y) (f y) ∧
      G.IsConvexMeasureEqPred148 (fun z => G.L (g z) (f z)) y = G.L (g y) (G.IsConvexMeasureEqPred148 f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, polynomialRingsDef_2 k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ norm_sum_le_lem (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ IsConvexMeasureEqPred100 (fderiv ℝ W y)) ∧
      ∀ w, norm_sum_le_lem (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • polynomialRingsDef_2 k W y

def IsPolynomialRingsEqPred600 : Prop := ∀ (n : ℕ) (Z : MatrixLinearNs2890 n),
  (∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → IsDetLtPred c ∧ ∀ y ∈ c.target, IsConvexMeasureEqPred100 (toP c y) ∧ IsConvexMeasureEqPred100 (convexMeasureDef_260 c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ convexMeasureDef_260 (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ y ∈ c.target, toP c y ∘L convexMeasureDef_260 c y = .id ℝ _ ∧ convexMeasureDef_260 c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → IsDetLtPred c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (mvpoly_poly_eq_lem_4 c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L mvpoly_poly_eq_lem_4 c c' (c x) ∧ convexMeasureDef_260 c' (c' x) = mvpoly_poly_eq_lem_4 c c' (c x) ∘L convexMeasureDef_260 c (c x) ∧
    mvpoly_poly_eq_lem_4 c' c (c' x) ∘L mvpoly_poly_eq_lem_4 c c' (c x) = .id ℝ _ ∧
    (IsDiffMemPred c → IsDiffMemPred c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ IsConvexMeasureEqPred100 (mvpoly_poly_eq_lem_4 c c' (c x)))) ∧
  (∀ c : ComplexAnalyticNs64 n Z.M, (∀ x ∈ c.source, ∃ c', IsDetLtPred c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (mvpoly_poly_eq_lem_4 c' c (c' x)).det) → IsDetLtPred c) ∧
  ∀ c : ComplexAnalyticNs64 n Z.M, (∀ x ∈ c.source, ∃ c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → IsDiffMemPred c

def IsConvexMeasurePropPred28 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : ConvexMeasureNs1070 n V) (_Z : MatrixLinearNs2890 n), Prop) : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ Z : MatrixLinearNs2890 n, p n V G Z

def IsConvexMeasureExistsPred98 : Prop := IsConvexMeasurePropPred28 fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, IsDetLtPred c → x ∈ c.source →
    u x = G.Γ (convexMeasureDef_260 c (c x)) (G.rep u c (c x)) ∧
      ∀ c', IsDetLtPred c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (mvpoly_poly_eq_lem_4 c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → IsConvexMeasureEventuallyPred26 (G.rep u)) ∧
  (∀ u : Z.M → V, IsConvexMeasureEventuallyPred26 (G.rep u) → IsConvexMeasureEventuallyPred26 (G.rep (G.convexMeasureDef_96 u)) ∧ ∀ c, IsDetLtPred c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.convexMeasureDef_96 u) c y = G.IsConvexMeasureEqPred148 (G.rep u c) y) ∧
  ∀ (c : ComplexAnalyticNs64 n Z.M) (K : Set (E n)) (f : E n → V), IsDetLtPred c → K ⊆ c.target → ConvexMeasureNs42 K f → IsConvexMeasureEventuallyPred26 (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.convexMeasureDef_96 (G.ext c f) = G.ext c (G.IsConvexMeasureEqPred148 f)

def IsConvexMeasureExistsPred86 : Prop := IsConvexMeasurePropPred28 fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.convexMeasureDef_672 a c) (c x)) → IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a)) ∧
  (∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ y ∈ c.target, (∀ a, (IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) → ContDiffAt ℝ ∞ (G.convexMeasureDef_672 a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.convexMeasureDef_672 a c y (G.rep u c y)) ∧
      ∀ a', G.convexMeasureDef_672 (a * a') c y = G.convexMeasureDef_672 a c y * G.convexMeasureDef_672 a' c y) ∧
    G.convexMeasureDef_672 1 c y = 1 ∧ G.convexMeasureDef_672 (fun _ => G.h) c y = G.h ∧ ∀ η, G.convexMeasureDef_672 (fun x => G.e (η x)) c y = G.e (convexMeasureDef_870 η c y)) ∧
  (∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, (convexMeasureDef_610 Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => convexMeasureDef_610 Z.g c z j k) y) ∧ G.convexMeasureDef_672 (fun _ => G.N) c y = G.N ∧
    G.convexMeasureDef_672 (fun x => G.L (Z.g x)) c y = G.L (convexMeasureDef_610 Z.g c y) ∧ G.convexMeasureDef_672 (fun x => G.Λ (Z.g x)) c y = G.Λ (convexMeasureDef_610 Z.g c y) ∧
    G.convexMeasureDef_672 (fun x => G.σ (Z.g x)) c y = G.σ (convexMeasureDef_610 Z.g c y) ∧
    (∀ μ, G.convexMeasureDef_672 (fun x => G.sumDef_80 (μ x)) c y = G.sumDef_80 (convexMeasureDef_224 μ c y) ∧ G.convexMeasureDef_672 (fun x => G.sumDef_116 (μ x)) c y = G.sumDef_116 (convexMeasureDef_224 μ c y)) ∧
    (∀ w, G.convexMeasureDef_672 (fun x => G.core_arithmetic_iff_lem_206 (w x)) c y = G.core_arithmetic_iff_lem_206 (convexMeasureDef_910 w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = detDef_4 Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def IsConvexMeasureMemPred10 : Prop := ∀ (n : ℕ) (Z : MatrixLinearNs2890 n) (c c' : ComplexAnalyticNs64 n Z.M) (x : Z.M), IsDiffMemPred c → IsDiffMemPred c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, ConvexMeasureNs16 μ c W x → ConvexMeasureNs16 μ c' (fun y => mvpoly_poly_eq_lem_4 c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x → ConvexMeasureNs16 μ c' (convexMeasureDef_910 w c') x) ∧ (∀ Ω : Z.M → ℂ, CoreArithmeticNs54 (n := n) Ω → IsMatrixLinearEventuallyPred26 (detDef_4 Ω c) (c x)) ∧
    convexMeasureDef_610 Z.g c (c x) = pull (mvpoly_poly_eq_lem_4 c c' (c x)) (convexMeasureDef_610 Z.g c' (c' x))

def IsConvexMeasureExistsPred12 : Prop := ∀ (n : ℕ) (Z : MatrixLinearNs2890 n), ∃ μ, Z.IsContMeasurableDetSubsetPred μ

structure ArtinGaloisSpreadNs4 {n m : ℕ} (Z : MatrixLinearNs2890 n) (c : Fin m → ComplexAnalyticNs64 n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  artin_galois_prop_lem_1672 : ∀ l, IsDiffMemPred (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, ConvexMeasureNs42 (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def IsCompactExistsPred2 : Prop := (∀ (n : ℕ) (Z : MatrixLinearNs2890 n) (c : Z.M → ComplexAnalyticNs64 n Z.M) (U : Z.M → Set (E n)),
    (∀ x, IsDiffMemPred (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), ArtinGaloisSpreadNs4 Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', ConvexMeasureNs42 K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), ConvexMeasureNs42 K χ → ConvexMeasureNs42 K fun y => β (χ y) (f y)

def norm_integral_eq_of_measurable_lem {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) (Z : MatrixLinearNs2890 n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def IsSumIffPred8 : Prop := IsConvexMeasurePropPred28 fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, IsConvexMeasureEventuallyPred26 (G.rep u) → IsConvexMeasureEventuallyPred26 (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.IsContMeasurableDetSubsetPred μ → ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : ComplexAnalyticNs64 n Z.M) (K : Set (E n)), IsDetLtPred c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * norm_integral_eq_of_measurable_lem G Z u (c.symm y) ∧ norm_integral_eq_of_measurable_lem G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def IsConvexMeasureExistsPred10 : Prop := IsConvexMeasurePropPred28 fun _ _ _ _ _ G Z => Nonempty (ArtinGaloisNs80 G Z)

def IsContCompactNormExistsPred : Prop := IsArtinGaloisEqPred414 fun n V _ _ _ G Z K =>
  (∀ s, Continuous (norm_integral_eq_of_measurable_lem G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, norm_integral_eq_of_measurable_lem G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, norm_integral_eq_of_measurable_lem G Z (K.ι s') x ≤ ε * norm_integral_eq_of_measurable_lem G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : ComplexAnalyticNs64 n Z.M) (A : Set (E n)), IsDetLtPred c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, ConvexMeasureNs42 A f → K.ι s = G.ext c f → ‖s‖ ≤ C * sqrtNormIntegralDef f) ∧
  (∀ (m : ℕ) (c : Fin m → ComplexAnalyticNs64 n Z.M) (A : Fin m → Set (E n)), (∀ l, IsDetLtPred (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def IsPolyExistsPred8 : Prop := IsArtinGaloisEqPred414 fun n V _ _ _ G Z K => (∀ a, IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) → K.IsCoreArithmeticPropPred12 (K.polynomial_rings_le_of_nat_deg_lem a) a) ∧
  (∀ X a, K.IsCoreArithmeticPropPred12 X a → K.polynomial_rings_le_of_nat_deg_lem a = X) ∧ (∀ u, IsConvexMeasureEventuallyPred26 (G.rep u) → K.ι (K.sum_eq_lem_32 u) = u) ∧
  (∀ y ∈ K.P.mvpoly_poly_exists_of_ideal_prime_lem, ∃ a, IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) ∧ K.IsCoreArithmeticPropPred12 y a) ∧ K.IsCoreArithmeticPropPred12 K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.IsCoreArithmeticPropPred12 K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.IsCoreArithmeticPropPred12 X a →
    K.IsCoreArithmeticPropPred12 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : ComplexAnalyticNs64 n Z.M) s, IsDiffMemPred c → ∀ y ∈ c.target, G.rep (K.ι (K.P.IsPolynomialRingsExistsPred102 s)) c y = G.matrixLinearDef_544 (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.derivDef_8 s)) c y = G.sumDef_238 (G.rep (K.ι s) c) y

def IsConvexMeasureEqPred74 : Prop := IsArtinGaloisEqPred414 fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def IsConvexMeasureEqPred146 : Prop := IsArtinGaloisEqPred414 fun _ _ _ _ _ _ _ K => K.P.SchemesCurvesNs918

section h_step_hyp_59206
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n}

def core_arithmetic_eq_of_matrix_lem_232 (G : ConvexMeasureNs1070 n V) (c : ComplexAnalyticNs64 n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def IsConvexMeasureExistsPred112 (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, ConvexMeasureNs42 A f → (∃ A', ConvexMeasureNs42 A' (F f)) ∧ sqrtNormIntegralDef (F f) ≤ M * sqrtNormIntegralDef f ∧
  ∀ A' f' (a : ℂ), ConvexMeasureNs42 A' f' → F (a • f + f') = a • F f + F f'

def IsConvexMeasurePropPred26 (K : ArtinGaloisNs80 G Z) {m : ℕ} (c : Fin m → ComplexAnalyticNs64 n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, core_arithmetic_eq_of_matrix_lem_232 G (c l) (fun y => χ l y • 1) (integralDef_4 κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end h_step_hyp_59206

def IsNormExistsPred34 : Prop := IsArtinGaloisEqPred414 fun n V _ _ _ G Z K => ∀ (c : ComplexAnalyticNs64 n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), IsDetLtPred c →
  A ⊆ c.target → ConvexMeasureNs42 A α → ConvexMeasureNs42 A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), IsConvexMeasureExistsPred112 F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = core_arithmetic_eq_of_matrix_lem_232 G c α F β (K.ι s)

def IsConvexMeasureEqPred20 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : MatrixLinearNs696 S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  IsArtinGaloisEqPred414 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → ComplexAnalyticNs64 n Z.M) A χ κ J, ArtinGaloisSpreadNs4 Z c A χ → ConvexMeasureNs466 κ → IsConvexMeasurePropPred26 K c χ κ J →
    p K.S K.P J

def IsNormExistsPred14 : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → ComplexAnalyticNs64 n Z.M) A χ κ, ArtinGaloisSpreadNs4 Z c A χ →
  ConvexMeasureNs466 κ → ∃ J, IsConvexMeasurePropPred26 K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def IsNormExistsPred94 : Prop := IsConvexMeasureEqPred20 fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def IsNormExistsPred64 : Prop := IsConvexMeasureEqPred20 fun _ _ _ P J => ∀ b ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def IsNormEventuallyPred4 : Prop := IsConvexMeasureEqPred20 fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def IsNormExistsPred50 : Prop := IsConvexMeasureEqPred20 fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def IsConvexMeasureEqPred70 : Prop := ∀ (n : ℕ) (Z₀ Z : MatrixLinearNs2890 n) (Φ : Z₀.M ≃ₜ Z.M),
  (IsConvexMeasureEqPred210 Φ → IsConvexMeasureEqPred210 Φ.symm ∧ ∀ c, IsDetLtPred c → IsDetLtPred (abs_le_of_sum_lem Φ c)) ∧
  (IsConvexMeasureEqPred214 Φ → IsConvexMeasureEqPred210 Φ ∧ ∀ c, IsDiffMemPred c → IsDiffMemPred (abs_le_of_sum_lem Φ c))

def IsConvexMeasurePropPred18 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ConvexMeasureNs1070 n V) (Z₀ Z : MatrixLinearNs2890 n) (h_step_hyp_46480 : ArtinGaloisNs80 G Z₀) (_K : ArtinGaloisNs80 G Z) (h_step_hyp_56892 : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  IsArtinGaloisEqPred414 fun n V _ _ _ G Z K => ∀ (Z₀ : MatrixLinearNs2890 n) (K₀ : ArtinGaloisNs80 G Z₀) (Φ : Z₀.M ≃ₜ Z.M), IsConvexMeasureEqPred210 Φ → p n V G Z₀ Z K₀ K Φ

def IsConvexMeasureExistsPred68 : Prop := IsConvexMeasurePropPred18 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, IsConvexMeasureMemPred8 K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def IsConvexMeasureMemPred4 : Prop := IsConvexMeasurePropPred18 fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', IsConvexMeasureMemPred8 K₀ K Φ e → IsConvexMeasureMemPred8 K K₀ Φ.symm e' →
  K.P.MatrixLinearStruct14 K₀.P e e' ∧ ∀ X a, K.IsCoreArithmeticPropPred12 X a → ∀ c c₀, IsDetLtPred c → IsDetLtPred c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (sumDef_32 e e' X s)) c₀ (c₀ x) = (G.Γ (mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem Φ c) (c₀ x)) * G.convexMeasureDef_672 a c (c (Φ x)) *
      G.Γ (mvpoly_poly_eq_lem_4 (abs_le_of_sum_lem Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def IsConvexMeasureEqPred132 : Prop := IsConvexMeasurePropPred18 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', IsConvexMeasureMemPred8 K₀ K Φ e → IsConvexMeasureMemPred8 K K₀ Φ.symm e' →
  IsMatrixLinearDvdPred2 Φ → MatrixLinearNs696.ArtinGaloisNs1422 K₀.d (sumDef_32 e e' K.P.L - K₀.P.L)

def IsConvexMeasureEqPred228 : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, IsConvexMeasureExistsPred108 μ →
  K.IsCoreArithmeticPropPred12 (K.sumDef_80 μ) (fun x => G.sumDef_80 (μ x)) ∧ K.IsCoreArithmeticPropPred12 (K.sumDef_116 μ) (fun x => G.sumDef_116 (μ x)) ∧ Commute (matrix_linear_eq_lem_166 (K.sumDef_80 μ)) K.P.IsPolynomialRingsExistsPred102 ∧
  ConvexMeasureNs1494 K.P.N (K.sumDef_80 μ) (-2) ∧ (∀ u v, K.P.Q (K.sumDef_80 μ u) v = K.P.Q u (K.sumDef_116 μ v)) ∧ (IsConvexMeasureExistsPred22 μ → MatrixLinearNs696.ArtinGaloisNs1422 K.P.IsPolynomialRingsExistsPred102 (K.sumDef_80 μ))

def IsDiffDerivMemPred : Prop := ∀ n : ℕ, TensorLiouvilleStruct46 fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def IsConvexMeasureEqPred50 : Prop := ∀ (n : ℕ) (Z₀ : MatrixLinearNs2890 n), TensorLiouvilleStruct46 fun B _ _ _ => ∀ (O : Set B) (Z : B → MatrixLinearNs2890 n) Φ μ 𝓢,
  ConvexMeasureStruct24 O Z Z₀ Φ μ 𝓢 → ∀ t : O, IsConvexMeasureEqPred210 (Φ t) ∧ (∀ v, IsConvexMeasureExistsPred108 (μ t v)) ∧
    ∀ (a : ℂ) v w x, norm_sum_le_lem (μ t (a • v + w) x) = a • norm_sum_le_lem (μ t v x) + norm_sum_le_lem (μ t w x)

def IsConvexMeasurePropPred34 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ConvexMeasureNs1070 n V) (Z₀ : MatrixLinearNs2890 n) (K₀ : ArtinGaloisNs80 G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (h_step_hyp_44118 : Set B) (Z : B → MatrixLinearNs2890 n) (K : ∀ t, ArtinGaloisNs80 G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (h_step_hyp_49136 : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (h_step_hyp_62570 : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  IsArtinGaloisEqPred414 fun n V _ _ _ G Z₀ K₀ => TensorLiouvilleStruct46 fun B _ _ _ => ∀ (O : Set B) (Z : B → MatrixLinearNs2890 n) (K : ∀ t, ArtinGaloisNs80 G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), ConvexMeasureStruct24 O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, IsConvexMeasureMemPred8 K₀ (K t) (Φ t) (e t) ∧ IsConvexMeasureMemPred8 (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def IsContEqPred2 : Prop := IsConvexMeasurePropPred34 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => sumDef_32 (e t) (e' t) (K t).P.σ) O
def IsConvexMeasureMemPred6 : Prop := IsConvexMeasurePropPred34 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  IsExpAbsExistsPred16 (fun t => sumDef_32 (e t) (e' t) (K t).P.N - sumDef_32 (e s) (e' s) (K s).P.N -
    (2 : ℂ) • sumDef_32 (e s) (e' s) ((K s).sumDef_80 (μ s (t - s)) + (K s).sumDef_116 (μ s (t - s)))) s
def IsDiffOnDiffMemPred2 : Prop := IsConvexMeasurePropPred34 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def Regular2 : Prop := IsArtinGaloisEqPred414 fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), MatrixLinearNs696.MatrixLinearNs2860 K.P.IsPolynomialRingsExistsPred102 u a →
  (card_abs_prod_le_lem n 0 (K.P.N - K.P.h)).completion u = u → card_abs_prod_le_lem n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : ComplexAnalyticNs64 n Z.M) (f : E n → V), IsDiffMemPred c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.matrixLinearDef_544 f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.IsPolynomialRingsExistsPred102 s = a

def IsConvexMeasureEventuallyPred18 : Prop := IsArtinGaloisEqPred414 fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.ConvexMeasureNs1628ᗮ →
  (∀ x, card_abs_prod_le_lem n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ card_abs_prod_le_lem n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : ComplexAnalyticNs64 n Z.M) (f : E n → V), IsDiffMemPred c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.matrixLinearDef_544 f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.ConvexMeasureNs1628ᗮ ∧ K.P.IsPolynomialRingsExistsPred102 s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ card_abs_prod_le_lem n k (G.N + G.h) (K.ι s x) = K.ι s x

structure PolynomialRingsNs260 : Prop where
  (PolynomialRingsNs498 : DiffOnDiffStruct4) (A1 : TensorLiouvilleStruct28) (A2 : TensorLiouvilleStruct42) (PolynomialRingsNs2220 : IsMatrixAbsEventuallyPred2)
  (WittSubspaceNs1172 : IsMatrixLinearMemPred6) (CoreArithmeticNs626 : IsMatrixLinearIffPred2) (ArtinGaloisNs1758 : IsFinrankNormExistsPred2) (MatrixLinearNs1630 : IsMatrixLinearExistsPred76) (MatrixLinearNs1214 : IsFinrankMemPred4) (MatrixLinearNs1352 : IsMatrixLinearExistsPred6) (MatrixLinearNs1398 : CoreArithmeticNs152)
  (PolynomialRingsNs2256 : IsMatrixNormExistsPred14)
  (MatrixLinearNs1222 : IsDetNormNeZeroPred) (CoreArithmeticNs3954 : IsConvexMeasureExistsPred104) (G2 : IsContDetNormEqPred) (ArtinGaloisNs2546 : IsSumEqZeroPred20) (ArtinGaloisNs678 : IsDetNeZeroPred2) (CoreArithmeticNs2394 : IsConvexMeasureNeZeroPred8) (MatrixLinearNs628 : IsConvexMeasureLePred144)
  (CombinatoricsGraphNs1000 : IsConvexMeasureIffPred20)
  (CoreArithmeticNs3744 : IsConvexMeasureEqZeroPred2) (E2 : IsDerivEqPred10) (PolynomialRingsNs606 : IsIntegralEqPred2) (ArtinGaloisNs896 : IsConvexMeasureExistsPred84) (E6 : IsDerivNormExistsPred4) (E7 : IsDiffOnDiffTendstoEventuallyPred) (E8 : IsDiffSumEventuallyPred) (matrix_linear_eq_zero_lem_172 : IsDiffDerivMemPred)
  (M0 : IsMatrixBijNormLePred)

structure PolynomialRingsNs32 : Prop extends PolynomialRingsNs260 where
  (D1 : IsPolynomialRingsEqPred600) (D2 : IsConvexMeasureExistsPred98) (MatrixLinearNs238 : IsConvexMeasureExistsPred86) (MatrixLinearNs1558 : IsConvexMeasureMemPred10) (CoreArithmeticNs3312 : IsCompactExistsPred2) (CoreArithmeticNs3264 : IsSumIffPred8) (ConvexMeasureNs358 : IsContCompactNormExistsPred)
  (CoreArithmeticNs2762 : IsPolyExistsPred8) (PolynomialRingsNs244 : IsConvexMeasureEqPred70) (ConvexMeasureNs1902 : IsNormExistsPred34)

structure CoreArithmeticNs2628 : Prop extends PolynomialRingsNs32 where
  (IsMvpolyPolyIdealExistsPred44 : IsConvexMeasureExistsPred136) (ConvexMeasureNs1752 : IsDetNormIntegralEqZeroPred) (K1 : IsConvexMeasureEqPred228) (BinaryPolynomial : IsConvexMeasureExistsPred68) (MatrixLinearNs1854 : IsConvexMeasureMemPred4) (CoreArithmeticNs1156 : IsConvexMeasureEqPred132) (PolynomialRingsNs1990 : IsConvexMeasureEqPred50)

structure ConvexMeasureNs1754 : Prop where
  PolynomialRingsNs498 : DiffOnDiffStruct4
  A1 : TensorLiouvilleStruct28
  A2 : TensorLiouvilleStruct42
  MatrixLinearNs2338 : TensorLiouvilleStruct28 → IsTensorLiouvilleMemPred12
  MatrixLinearNs224 : IsDiffDerivEventuallyPred
  PolynomialRingsNs1828 : DiffOnDiffStruct4 → TensorLiouvilleStruct28 → IsTensorLiouvilleMemPred12 → IsDiffDerivEventuallyPred → IsNormEventuallyPred8
  ArtinGaloisNs1548 : DiffOnDiffStruct4 → TensorLiouvilleStruct28 → IsTensorLiouvilleMemPred12 → IsDiffDerivEventuallyPred → IsTensorLiouvilleMemPred
  PolynomialRingsNs2220 : TensorLiouvilleStruct28 → IsNormEventuallyPred8 → IsTensorLiouvilleMemPred → IsMatrixAbsEventuallyPred2
  C0 : TensorLiouvilleStruct28 → IsMatrixBijNormLePred → IsSubmoduleMatrixNormLePred
  C1 : IsMatrixBijNormLePred → IsContAbsMemPred2
  ArtinGaloisNs674 : LinIndepSubmoduleMatrixStruct2 → IsMatrixDetExpEventuallyPred → IsTensorLiouvilleEqZeroPred
  MatrixLinearNs1582 : IsMatrixBijNormLePred → LinIndepSubmoduleMatrixStruct2 → ConvexMeasureNs1350 → IsMatrixDetExpEventuallyPred → IsSubmoduleMatrixNormLePred → IsSubmoduleDerivLtPred
  PolynomialRingsNs1868 : IsContNormLePred → IsContAbsMemPred2 → IsSubmoduleDerivLtPred → IsDiffOnDiffDerivLePred
  WittSubspaceNs1172 : TensorLiouvilleStruct28 → TensorLiouvilleStruct42 → IsMatrixLinearMemPred6
  SchemesCurvesNs650 : TendstoNormStruct
  CoreArithmeticNs626 : IsMatrixLinearMemPred6 → TendstoNormStruct → IsMatrixLinearIffPred2
  ArtinGaloisNs1758 : IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsFinrankNormExistsPred2
  MatrixLinearNs1630 : IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsFinrankNormExistsPred2 → IsMatrixLinearExistsPred76
  MatrixLinearNs1214 : TensorLiouvilleStruct28 → IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsMatrixLinearExistsPred76 → IsFinrankMemPred4
  MatrixLinearNs1352 : TensorLiouvilleStruct42 → IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsMatrixLinearExistsPred76 → IsFinrankMemPred4 → IsMatrixLinearExistsPred6
  MatrixLinearNs1398 : TensorLiouvilleStruct28 → IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsMatrixLinearExistsPred76 → IsFinrankMemPred4 → IsMatrixLinearExistsPred6 → CoreArithmeticNs152
  MatrixLinearNs1486 : IsMatrixLinearMemPred6 → IsMatrixLinearExistsPred6 → IsContEqPred
  PolynomialRingsNs2256 : TensorLiouvilleStruct28 → IsMatrixLinearMemPred6 → IsFinrankMemPred4 → IsMatrixLinearExistsPred6 → IsContEqPred → IsMatrixNormExistsPred14
  MatrixLinearNs1222 : IsDetNormNeZeroPred
  CoreArithmeticNs3954 : IsConvexMeasureExistsPred104
  G2 : IsDetNormNeZeroPred → IsContDetNormEqPred
  ArtinGaloisNs2546 : IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20
  ArtinGaloisNs678 : TensorLiouvilleStruct28 → TensorLiouvilleStruct42 → IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 → IsDetNeZeroPred2
  CoreArithmeticNs2394 : TensorLiouvilleStruct28 → IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 → IsDetNeZeroPred2 → IsConvexMeasureNeZeroPred8
  MatrixLinearNs628 : TensorLiouvilleStruct28 → IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 → IsDetNeZeroPred2 → IsConvexMeasureNeZeroPred8 → IsConvexMeasureLePred144
  CombinatoricsGraphNs1000 : TensorLiouvilleStruct28 → IsSumEqZeroPred20 → IsConvexMeasureIffPred20
  CoreArithmeticNs3744 : IsDetNormNeZeroPred → IsSumEqZeroPred20 → IsConvexMeasureEqZeroPred2
  E2 : IsContDetNormEqPred → IsSumEqZeroPred20 → IsConvexMeasureEqZeroPred2 → IsDerivEqPred10
  PolynomialRingsNs606 : IsIntegralEqPred2
  CoreArithmeticNs2568 : IsContIntegrableMeasurableLePred2
  ArtinGaloisNs896 : IsConvexMeasureEqZeroPred2 → IsContIntegrableMeasurableLePred2 → IsConvexMeasureExistsPred84
  E6 : IsContIntegrableMeasurableLePred2 → IsDerivNormExistsPred4
  E7 : IsConvexMeasureExistsPred104 → IsContIntegrableMeasurableLePred2 → IsConvexMeasureExistsPred84 → IsDiffSumEventuallyPred → IsDiffOnDiffTendstoEventuallyPred
  E8 : IsDetNormNeZeroPred → IsSumEqZeroPred20 → IsConvexMeasureEqZeroPred2 → IsDiffSumEventuallyPred
  matrix_linear_eq_zero_lem_172 : IsDiffDerivMemPred
  D1 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600
  D2 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98
  MatrixLinearNs238 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureMemPred10 → IsConvexMeasureExistsPred86
  MatrixLinearNs1558 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureMemPred10
  PolynomialRingsNs1000 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred86 → IsConvexMeasureExistsPred12
  CoreArithmeticNs3312 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsCompactExistsPred2
  CoreArithmeticNs3264 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98 → IsConvexMeasureExistsPred86 → IsSumIffPred8
  MatrixLinearNs1044 : PolynomialRingsNs32 → IsConvexMeasureExistsPred12 → IsConvexMeasureExistsPred10
  ConvexMeasureNs358 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98 → IsConvexMeasureExistsPred86 → IsSumIffPred8 → IsContCompactNormExistsPred
  CoreArithmeticNs2762 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98 → IsConvexMeasureExistsPred86 → IsCompactExistsPred2 → IsSumIffPred8 → IsContCompactNormExistsPred → IsPolyExistsPred8
  ConvexMeasureNs1820 : PolynomialRingsNs32 → IsConvexMeasureEqPred74
  ConvexMeasureNs532 : PolynomialRingsNs32 → IsConvexMeasureEqPred74 → IsConvexMeasureEqPred146
  PolynomialRingsNs244 : IsPolynomialRingsEqPred600 → IsConvexMeasureEqPred70
  ConvexMeasureNs1902 : PolynomialRingsNs260 → IsConvexMeasureExistsPred98 → IsCompactExistsPred2 → IsContCompactNormExistsPred → IsNormExistsPred34
  ConvexMeasureNs1344 : PolynomialRingsNs32 → IsNormExistsPred14
  CoreArithmeticNs820 : PolynomialRingsNs32 → IsNormExistsPred94
  CoreArithmeticNs2978 : PolynomialRingsNs32 → IsNormExistsPred64
  IsComplexAnalyticMemPred12 : PolynomialRingsNs32 → IsNormEventuallyPred4
  IsMatrixLinearEqPred602 : PolynomialRingsNs32 → IsNormExistsPred50
  ConvexMeasureNs1752 : PolynomialRingsNs32 → IsDetNormIntegralEqZeroPred
  K1 : PolynomialRingsNs32 → IsConvexMeasureEqPred228
  BinaryPolynomial : PolynomialRingsNs32 → IsConvexMeasureExistsPred68
  MatrixLinearNs1854 : PolynomialRingsNs32 → IsConvexMeasureExistsPred68 → IsConvexMeasureMemPred4
  CoreArithmeticNs1156 : PolynomialRingsNs32 → IsConvexMeasureMemPred4 → IsConvexMeasureEqPred132
  PolynomialRingsNs1990 : PolynomialRingsNs32 → IsConvexMeasureEqPred50
  MatrixLinearNs1474 : CoreArithmeticNs2628 → IsContEqPred2
  AbelianHeightsNs94 : CoreArithmeticNs2628 → IsConvexMeasureMemPred6
  CoreArithmeticNs3086 : CoreArithmeticNs2628 → IsDiffOnDiffMemPred2
  T1 : CoreArithmeticNs2628 → Regular2
  MatrixLinearNs352 : CoreArithmeticNs2628 → Regular2 → IsConvexMeasureEventuallyPred18
  ConvexMeasureNs388 : CoreArithmeticNs2628 → IsNormLePred
  CoreArithmeticNs1448 : CoreArithmeticNs2628 → IsNormExistsPred84
  CoreArithmeticNs370 : CoreArithmeticNs2628 → IsContEqPred2 → IsConvexMeasureMemPred6 → IsDiffOnDiffMemPred2 → IsMatrixAbsExistsPred2
  ConvexMeasureNs174 : CoreArithmeticNs2628 → IsConvexMeasureEventuallyPred18 → IsConvexMeasureEqPred44

structure CoreArithmeticNs14 : Prop where
  (M0 : IsMatrixBijNormLePred) (MatrixLinearNs328 : LinIndepSubmoduleMatrixStruct2) (MatrixLinearNs2616 : ConvexMeasureNs1350) (MatrixLinearNs228 : IsMatrixDetExpEventuallyPred) (S1 : IsContNormLePred)

structure CoreArithmeticNs96 : Prop extends CoreArithmeticNs2628 where
  (ConvexMeasureNs388 : IsNormLePred) (CoreArithmeticNs1448 : IsNormExistsPred84) (CoreArithmeticNs370 : IsMatrixAbsExistsPred2) (ConvexMeasureNs174 : IsConvexMeasureEqPred44) (MatrixLinearNs352 : IsConvexMeasureEventuallyPred18)
  (C1 : IsContAbsMemPred2) (ArtinGaloisNs674 : IsTensorLiouvilleEqZeroPred) (MatrixLinearNs1582 : IsSubmoduleDerivLtPred) (PolynomialRingsNs1868 : IsDiffOnDiffDerivLePred) (MatrixLinearNs328 : LinIndepSubmoduleMatrixStruct2)

theorem ConvexMeasureNs1754.lib (R : ConvexMeasureNs1754) (o : CoreArithmeticNs14) : PolynomialRingsNs260 :=
  have a3 := R.MatrixLinearNs2338 R.A1
  have mvpoly_poly_eq_lem_1986 := R.WittSubspaceNs1172 R.A1 R.A2
  have polynomial_rings_eq_lem_3516 := R.CoreArithmeticNs626 mvpoly_poly_eq_lem_1986 R.SchemesCurvesNs650
  have polynomial_rings_exists_lem_690 := R.ArtinGaloisNs1758 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  have core_arithmetic_le_lem_4402 := R.MatrixLinearNs1630 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
  have val_fld_2500 := R.MatrixLinearNs1214 R.A1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402
  have val_fld_2352 := R.MatrixLinearNs1352 R.A2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402 val_fld_2500
  have g2 := R.G2 R.MatrixLinearNs1222
  have coreArithmeticDef_2204 := R.ArtinGaloisNs2546 R.MatrixLinearNs1222 g2
  have artin_galois_eq_lem_10278 := R.ArtinGaloisNs678 R.A1 R.A2 R.MatrixLinearNs1222 g2 coreArithmeticDef_2204
  have artin_galois_eq_lem_1364 := R.CoreArithmeticNs2394 R.A1 R.MatrixLinearNs1222 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
  have e1 := R.CoreArithmeticNs3744 R.MatrixLinearNs1222 coreArithmeticDef_2204
  have matrix_linear_eq_lem_8308 := R.ArtinGaloisNs896 e1 R.CoreArithmeticNs2568
  have witt_subspace_eq_lem_2668 := R.E8 R.MatrixLinearNs1222 coreArithmeticDef_2204 e1
  ⟨R.PolynomialRingsNs498, R.A1, R.A2, R.PolynomialRingsNs2220 R.A1 (R.PolynomialRingsNs1828 R.PolynomialRingsNs498 R.A1 a3 R.MatrixLinearNs224) (R.ArtinGaloisNs1548 R.PolynomialRingsNs498 R.A1 a3 R.MatrixLinearNs224), mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352,
    R.MatrixLinearNs1398 R.A1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352, R.PolynomialRingsNs2256 R.A1 mvpoly_poly_eq_lem_1986 val_fld_2500 val_fld_2352 (R.MatrixLinearNs1486 mvpoly_poly_eq_lem_1986 val_fld_2352), R.MatrixLinearNs1222, R.CoreArithmeticNs3954, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, R.MatrixLinearNs628 R.A1 R.MatrixLinearNs1222 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364,
    R.CombinatoricsGraphNs1000 R.A1 coreArithmeticDef_2204, e1, R.E2 g2 coreArithmeticDef_2204 e1, R.PolynomialRingsNs606, matrix_linear_eq_lem_8308, R.E6 R.CoreArithmeticNs2568, R.E7 R.CoreArithmeticNs3954 R.CoreArithmeticNs2568 matrix_linear_eq_lem_8308 witt_subspace_eq_lem_2668, witt_subspace_eq_lem_2668, R.matrix_linear_eq_zero_lem_172, o.M0⟩

theorem ConvexMeasureNs1754.calc (R : ConvexMeasureNs1754) (o : CoreArithmeticNs14) : PolynomialRingsNs32 :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.MatrixLinearNs238 l d1 (R.MatrixLinearNs1558 l d1)
  have combinatorics_graph_eq_lem_3330 := R.CoreArithmeticNs3312 l d1
  have matrix_eq_zero_lem_198 := R.CoreArithmeticNs3264 l d1 d2 d3
  have h_step_hyp_39832 := R.ConvexMeasureNs358 l d1 d2 d3 matrix_eq_zero_lem_198
  ⟨l, d1, d2, d3, R.MatrixLinearNs1558 l d1, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, h_step_hyp_39832, R.CoreArithmeticNs2762 l d1 d2 d3 combinatorics_graph_eq_lem_3330 matrix_eq_zero_lem_198 h_step_hyp_39832, R.PolynomialRingsNs244 d1, R.ConvexMeasureNs1902 l d2 combinatorics_graph_eq_lem_3330 h_step_hyp_39832⟩

theorem ConvexMeasureNs1754.convex_measure_eq_lem_1856 (R : ConvexMeasureNs1754) (o : CoreArithmeticNs14) : IsConvexMeasureExistsPred136 := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.MatrixLinearNs1044 c (R.PolynomialRingsNs1000 c.toPolynomialRingsNs260 c.D1 c.MatrixLinearNs238) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.CoreArithmeticNs3312.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.ArtinGaloisNs896.1 n
  obtain ⟨J, matrix_eq_zero_lem_168, hb, hs⟩ := R.ConvexMeasureNs1344 c n V G Z K m _ A χ κ hp hκ
  have h2 := R.CoreArithmeticNs820 c n V G Z K m _ A χ κ J hp hκ matrix_eq_zero_lem_168
  have hP : K.P.IsMatrixLinearExistsPred410 := ⟨R.ConvexMeasureNs532 c (R.ConvexMeasureNs1820 c) n V G Z K, J, hs, hb, h2.1, R.CoreArithmeticNs2978 c n V G Z K m _ A χ κ J hp hκ matrix_eq_zero_lem_168, h2.2,
    R.IsComplexAnalyticMemPred12 c n V G Z K m _ A χ κ J hp hκ matrix_eq_zero_lem_168, R.IsMatrixLinearEqPred602 c n V G Z K m _ A χ κ J hp hκ matrix_eq_zero_lem_168⟩
  exact ⟨hP, (c.ArtinGaloisNs1758 K.S K.P hP).2.1⟩

theorem ConvexMeasureNs1754.core_arithmetic_eq_zero_lem_8 (R : ConvexMeasureNs1754) (o : CoreArithmeticNs14) : CoreArithmeticNs96 :=
  have c := R.calc o
  have core_arithmetic_ne_zero_lem_70 := R.MatrixLinearNs1854 c (R.BinaryPolynomial c)
  have h : CoreArithmeticNs2628 := ⟨c, R.convex_measure_eq_lem_1856 o, R.ConvexMeasureNs1752 c, R.K1 c, R.BinaryPolynomial c, core_arithmetic_ne_zero_lem_70, R.CoreArithmeticNs1156 c core_arithmetic_ne_zero_lem_70, R.PolynomialRingsNs1990 c⟩
  have t2 := R.MatrixLinearNs352 h (R.T1 h)
  have matrix_linear_eq_lem_12938 := R.MatrixLinearNs1582 o.M0 o.MatrixLinearNs328 o.MatrixLinearNs2616 o.MatrixLinearNs228 (R.C0 R.A1 o.M0)
  ⟨h, R.ConvexMeasureNs388 h, R.CoreArithmeticNs1448 h, R.CoreArithmeticNs370 h (R.MatrixLinearNs1474 h) (R.AbelianHeightsNs94 h) (R.CoreArithmeticNs3086 h), R.ConvexMeasureNs174 h t2, t2, R.C1 o.M0, R.ArtinGaloisNs674 o.MatrixLinearNs328 o.MatrixLinearNs228, matrix_linear_eq_lem_12938,
    R.PolynomialRingsNs1868 o.S1 (R.C1 o.M0) matrix_linear_eq_lem_12938, o.MatrixLinearNs328⟩

end ProjectiveVarieties.CoreArithmeticNs3214
