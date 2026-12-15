import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

variable {n : ℕ} {Z X : MatrixLinearNs2890 n}

def core_arithmetic_eq_lem_236 (ψ : Z.M → X.M) (c : ComplexAnalyticNs64 n Z.M) (c' : ComplexAnalyticNs64 n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def matrix_det_prod_eq_lem (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (core_arithmetic_eq_lem_236 ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : ComplexAnalyticNs64 n Z.M) (c' : ComplexAnalyticNs64 n X.M) (z : Z.M) : Prop :=
  IsDiffMemPred c ∧ IsDiffMemPred c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def IsPolynomialRingsEqPred4 (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ IsMatrixLinearEventuallyPred26 (core_arithmetic_eq_lem_236 ψ c c') (c z) ∧
  IsMatrixLinearEventuallyPred26 (fun y => (matrix_linear_eq_lem_128 (toP c' (core_arithmetic_eq_lem_236 ψ c c' y))).det * F (c.symm y)) (c z)

def PolynomialRingsNs958 (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := IsConvexMeasureExistsPred108 ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', ConvexMeasureNs16 μ c W z ∧ ConvexMeasureNs16 ν c' W' (ψ z) ∧
    IsMatrixLinearEventuallyPred26 (fun y => convexMeasureDef_260 c' (core_arithmetic_eq_lem_236 ψ c c' y) (w (c.symm y)) - fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') y (W y) + W' (core_arithmetic_eq_lem_236 ψ c c' y)) (c z)

def ConvexMeasureNs1070.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (matrix_det_prod_eq_lem ψ z) (a z G.top)

def ConvexMeasureNs1070.convex_measure_le_lem_2416 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.sumDef_80 (ν x)).prod

def IsDetDerivExistsPred : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : CoreArithmeticNs1920 n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → IsConvexMeasureEqPred100 A → (∀ w, convexMeasureDef_628 g' (A w) ≤ convexMeasureDef_628 g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), IsMatrixLinearEventuallyPred26 τ y → IsMatrixLinearEventuallyPred26 φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.matrixLinearDef_544 u (τ y) = 0 → G.matrixLinearDef_544 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → IsMatrixLinearEventuallyPred26 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.core_arithmetic_iff_lem_206 (w z) (u (τ z)))) y ∧
        G.matrixLinearDef_544 (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.core_arithmetic_iff_lem_206 (w z) (u (τ z)))) y =
          G.sumDef_80 (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.sumDef_80 (fderiv ℝ W' (τ y)) (u (τ y))))

def IsMatrixLinearEqPred1522 : Prop := IsConvexMeasurePropPred28 fun n V _ _ _ G Z => ∀ (X : MatrixLinearNs2890 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), IsPolynomialRingsEqPred4 ψ F →
  CoreArithmeticNs54 (n := n) (fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det) ∧ (∀ z, IsConvexMeasureEqPred100 (matrix_det_prod_eq_lem ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → IsMatrixLinearEventuallyPred26 (core_arithmetic_eq_lem_236 ψ c c') (c z) ∧
    IsMatrixLinearEventuallyPred26 (fun y => (matrix_linear_eq_lem_128 (toP c' (core_arithmetic_eq_lem_236 ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (convexMeasureDef_260 c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, IsConvexMeasureExistsPred108 ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 l) c' y G.top) y ∧ G.matrixLinearDef_544 (fun y => G.convexMeasureDef_672 (G.convex_measure_le_lem_2416 l) c' y G.top) y = 0

def IsDetExistsPred : Prop := IsArtinGaloisEqPred414 fun n _ _ _ _ G Z K => ∀ (X : MatrixLinearNs2890 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), IsPolynomialRingsEqPred4 ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsFrame b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, PolynomialRingsNs958 ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.convex_measure_le_lem_2416 (l.map Prod.snd) (ψ z)) ∧ K.P.IsPolynomialRingsExistsPred102 s = 0 ∧
        co b s = (l.map fun q => matrixLinearDef_1188 b (K.sumDef_80 q.1)).prod *ᵥ co b (K.top fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det)

def IsMatrixLinearExistsPred72 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : MatrixLinearNs2890 n) (K : ArtinGaloisNs80 G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  IsPolynomialRingsEqPred4 ψ F → (∀ z w, convexMeasureDef_628 (X.g (ψ z)) (matrix_det_prod_eq_lem ψ z w) ≤ convexMeasureDef_628 (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsFrame b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, PolynomialRingsNs958 ψ q.1 q.2 ∧
      ∀ x w, convexMeasureDef_628 (X.g x) (norm_sum_le_lem (q.2 x) w) ≤ c ^ 2 * convexMeasureDef_628 (X.g x) w) →
      matrixNormSumDef ((l.map fun q => matrixLinearDef_1188 b (K.sumDef_80 q.1)).prod *ᵥ co b (K.top fun z => F z * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def IsMatrixLinearEqPred1008 : Prop := IsConvexMeasurePropPred18 fun _ _ _ _ _ _ _ _ K₀ K Φ => IsMatrixLinearDvdPred2 Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure MatrixLinearNs1192 : Prop where
  L1 : PolynomialRingsNs260 → IsDetDerivExistsPred
  L2 : PolynomialRingsNs32 → IsMatrixLinearEqPred1522
  ArtinGaloisNs1838 : CoreArithmeticNs2628 → IsDetDerivExistsPred → IsMatrixLinearEqPred1522 → IsDetExistsPred
  ConvexMeasureNs386 : CoreArithmeticNs2628 → IsDetDerivExistsPred → IsMatrixLinearEqPred1522 → IsDetExistsPred → IsMatrixLinearExistsPred72
  MatrixLinearNs992 : CoreArithmeticNs2628 → IsMatrixLinearEqPred1008

theorem MatrixLinearNs1192.core_arithmetic_eq_zero_lem_8 (R : MatrixLinearNs1192) (h : CoreArithmeticNs2628) : IsMatrixLinearExistsPred72 ∧ IsMatrixLinearEqPred1008 :=
  have l1 := R.L1 h.toPolynomialRingsNs32.toPolynomialRingsNs260
  have sqrtNormIntegralDef := R.L2 h.toPolynomialRingsNs32
  ⟨R.ConvexMeasureNs386 h l1 sqrtNormIntegralDef (R.ArtinGaloisNs1838 h l1 sqrtNormIntegralDef), R.MatrixLinearNs992 h⟩

end ProjectiveVarieties.CoreArithmeticNs3214
