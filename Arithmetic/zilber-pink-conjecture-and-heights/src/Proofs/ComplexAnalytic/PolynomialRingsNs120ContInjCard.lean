import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.PolynomialRings.MatrixLinearNs826Iff160
import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.PolynomialRings.CoreArithmeticNs1418PolynomialRings1176

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial Complex Filter Topology
open scoped Real

def ContInjCardStruct {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 J)) (K : MatrixLinearNs2726.ArtinGaloisNs950 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (MatrixLinearNs2726.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = MatrixLinearNs2108 a ∧ ∀ i, CoreArithmeticNs1418.CoreArithmeticNs2090 L b fun t => g (z t) i
def IsDetNeZeroPred : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → matrixDef_346 n q) G' T (κ : CombinatoricsGraphNs978 n), ContainsSpecialLinear R → m ≤ R → PolynomialRingsNs1072 R (MatrixLinearNs1610 1000 a) f →
  (∀ i, CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 1000 a) (f · i)) → TensorLiouvilleNs16 R G G' T → WittSubspaceNs1120 R (fun z => Fin.append (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z)) G → κ.det ≠ 0 →
  (∀ i k, CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) (fun z => f (complexAnalyticDef_42 z)) fun z => ((G z)ᵀ * κ * G z : CombinatoricsGraphNs978 q) i k) →
  ContInjCardStruct (fun z => Sum.elim (f (complexAnalyticDef_42 z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def tensorPower (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : PolynomialRingsNs280)
def matrixLinearDef_38 (y : IsPolynomialRingsEqPred490 D.n ℝ) (e : IsPolynomialRingsEqPred490 D.n ℂ) : ℝ := (star e ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ e).re
structure CoreArithmeticNs1034 (b : ℕ) : Prop where
  matrix_linear_le_lem_2338 : ContainsSpecialLinear b ∧ ConvexMeasurePermNs D.L b
  matrix_linear_eq_lem_7046 : ∀ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  matrix_linear_exists_lem_1406 : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, matrixLinearDef_38 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * matrixLinearDef_38 D y (D.pm y *ᵥ e)
structure IsPolynomialRingsEqPred380 (K : MatrixLinearNs826.CoreArithmeticNs812 D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  matrixLinearDef_486 : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (tensorPower b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : CoreArithmeticNs1920 D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.artinGaloisDef_152 D.y₀ = 0 ∧
    Ψ * ((matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def CoreArithmeticNs2402 {q : ℕ} (S₀ : CombinatoricsGraphNs978 q) (S₁ : matrixDef_346 q D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) (G : matrixDef_346 D.n q) : Prop := S₁ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = S₁ ∧
  (∀ v, D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure MatrixLinearNs2194 (M : ℕ) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (IsPolynomialRingsEqPred490 D.n ℝ))
    (ψ : IsPolynomialRingsEqPred490 D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D (ψ · i) y
  inv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ O, arithmeticAction γ y ∈ O ∧ ψ (arithmeticAction γ y) = ψ y
  mvpolyPolyDef_720 : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, PolynomialRingsNs1074 ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  sum_ne_zero_of_abs_lem : ∀ y ∈ O, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ‖arithmeticAction γ y‖ ≤ tensorPower b ‖ψ y‖
structure MatrixLinearNs718 (M b : ℕ) {r q : ℕ} (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (ψ : IsPolynomialRingsEqPred490 D.n ℝ → V r) (G : IsPolynomialRingsEqPred490 D.n ℝ → matrixDef_346 D.n q) (G' : IsPolynomialRingsEqPred490 D.n ℝ → matrixDef_346 q D.n)
    (S₀ : CombinatoricsGraphNs978 q) (S₁ : matrixDef_346 q D.n) : Prop where
  artin_galois_prop_lem_1672 : q ≤ b ∧ ∀ y ∈ O, ∀ i k, MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D (G · i k) y ∧ MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D (G' · k i) y
  inv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (arithmeticAction γ y) = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ * G y ∧ G' (arithmeticAction γ y) * CombinatoricsGraphNs1064.IsAbsPropPred2 D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ CoreArithmeticNs2402 D S₀ S₁ y (G y)
  deriv_sum_eq_of_coeff_lem : ∃ Ω : Fin r → CoreArithmeticNs1920 q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : matrixDef_346 D.n q) i k
  artinGaloisDef_1108 : ∃ Γ : CoreArithmeticNs1920 q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * G y = Γ.map (eval (ψ y))
  matrixLinearDef_1292 : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ tensorPower b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ tensorPower b (‖y‖ + ‖ψ y‖)
def ArtinGaloisNs142 (M : ℕ) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (IsPolynomialRingsEqPred490 D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : IsPolynomialRingsEqPred490 D.n ℝ → V r) (G : _ → matrixDef_346 D.n q), ∃ G' S₀ S₁,
    MatrixLinearNs2194 D M θ ζ b O ψ ∧ MatrixLinearNs718 D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def ConvexMeasureNs2114 (M : ℕ) (y : V a → IsPolynomialRingsEqPred490 D.n ℝ) (T : Fin a → matrixLinearDef_768 D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (IsPolynomialRingsExistsPred124 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (IsPolynomialRingsExistsPred124 1 a) ∧
    ∀ j, T j ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y (z + Pi.single j 1) = arithmeticAction (T j) (y z)
def sumDef_266 (N : Fin a → IsPolynomialRingsEqPred490 D.n ℚ) (z : V a) : IsPolynomialRingsEqPred490 D.n ℂ := ∑ j, z j • mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j))
def IsInjEqZeroPred (R : ℕ) (N : Fin a → IsPolynomialRingsEqPred490 D.n ℚ) : Prop := a ≤ R ∧ MatrixLinearNs1734 R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def MatrixLinearProductsNs (e : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.SchemesCurvesNs116 (w • mvpoly_poly_eq_lem_10 e) x y
def CoreArithmeticNs1322 {K : Type} [Field K] (e h f : IsPolynomialRingsEqPred490 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def IsComplexAnalyticEqPred180 (h : IsPolynomialRingsEqPred490 D.n ℝ) (l : ℤ) (w : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def ArtinGaloisNs3170 (R : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : CoreArithmeticNs1920 D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, MatrixLinearNs2372.ConvexMeasureNs1494 (1 / R) ((MatrixLinearNs2372.matrixMatrixDef_80 P)ᵀ * D.exp_norm_exists_lem_6 y * MatrixLinearNs2372.matrixMatrixDef_80 P) χ
end

def IsCoreArithmeticExistsPred514 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), MatrixLinearNs2194 D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (MatrixLinearNs1610 1000 a) → Set.MapsTo g (MatrixLinearNs1610 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, ConvexMeasureNs2114 M y T ∧ y 0 = y₁ ∧ ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y z ∈ O ∧ ψ (y z) = g (complexAnalyticDef_42 z)
def MatrixStruct62 : Prop := ∀ (D : PolynomialRingsNs280) M R a (y : V a → IsPolynomialRingsEqPred490 D.n ℝ) T, CoreArithmeticNs1034 D R → a ≤ R → ConvexMeasureNs2114 M y T → ‖y 0‖ ≤ R → ∃ N, IsInjEqZeroPred (A 1 R) N ∧
  (∀ j, CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) = D.e2 (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j))) ∧ MatrixLinearNs1282 (A 1 R) (T j)) ∧ ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def MatrixStruct18 : Prop := ∀ (D : PolynomialRingsNs280) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.SchemesCurvesNs116 (w • mvpoly_poly_eq_lem_10 e) x y) → MatrixLinearProductsNs e
def MvpolyPolyPrimeStruct46 : Prop := ∀ (D : PolynomialRingsNs280) M R R' a q (y : V a → IsPolynomialRingsEqPred490 D.n ℝ) T N (G : _ → matrixDef_346 D.n q) G' S₀ S₁, CoreArithmeticNs1034 D R → ConvexMeasureNs2114 M y T → ‖y 0‖ ≤ R → IsInjEqZeroPred R N →
  (∀ j, CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) = D.e2 (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j)))) → TensorLiouvilleNs16 R' G G' (fun j => CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j)) →
  (∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, CoreArithmeticNs2402 D S₀ S₁ (y z) (G z)) → (∀ j, MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.SchemesCurvesNs116 (sumDef_266 N fun j => I * (z j).im) x (y z)
def CoreArithmeticNs124 : Prop := ∀ (D : PolynomialRingsNs280) R e, CoreArithmeticNs1034 D R → ad D.L ℝ e ^ 3 = 0 → MatrixLinearProductsNs e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.SchemesCurvesNs116 ((I * t) • mvpoly_poly_eq_lem_10 e) x y →
  (∀ v, matrixLinearDef_38 D y (D.pm y *ᵥ D.e2 ((I * t) • mvpoly_poly_eq_lem_10 e) *ᵥ v) ≤ R * matrixLinearDef_38 D x v) ∧ t ^ 2 * matrixLinearDef_38 D y (mvpoly_poly_eq_lem_10 e) ≤ A 1 R
def ArtinGaloisNs46 : Prop := ∀ (D : PolynomialRingsNs280) (R : ℕ) (e h f y : IsPolynomialRingsEqPred490 D.n ℝ) (t : ℝ), ContainsSpecialLinear R → ConvexMeasurePermNs D.L R → y ∈ matrix_linear_nonempty_lem_12 D.L → CoreArithmeticNs1322 e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, matrixLinearDef_38 D y (D.pm y *ᵥ D.e2 ((I * t) • mvpoly_poly_eq_lem_10 e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, IsComplexAnalyticEqPred180 h l w → matrixLinearDef_38 D y (mvpoly_poly_eq_lem_10 w) * (1 + t) ^ l ≤ absDef_436 4 R * ‖w‖ ^ 2
def MatrixLinearNs1216 : Prop := ∀ (D : PolynomialRingsNs280) (e h f : IsPolynomialRingsEqPred490 D.n ℝ), CoreArithmeticNs1322 e h f → MatrixLinearProductsNs e → ∀ x ∈ D.X, ∃ w₁ w₂, IsComplexAnalyticEqPred180 h 1 w₁ ∧ IsComplexAnalyticEqPred180 h 2 w₂ ∧
  ∀ u y, IsComplexAnalyticEqPred180 h 2 u → D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 u) x y → PureShimura.N.mvpolyPolyDef_720 D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def IsAbsSumExistsPred12 : Prop := ∀ (D : PolynomialRingsNs280) R a (N : Fin a → IsPolynomialRingsEqPred490 D.n ℚ), ContainsSpecialLinear R → ConvexMeasurePermNs D.L R → IsInjEqZeroPred R N → (∀ j, MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (N j))) →
  ∃ (h f : Fin a → IsPolynomialRingsEqPred490 D.n ℚ) (P : CoreArithmeticNs1920 D.n ℤ) (l : Fin a → Fin D.n → ℤ), MatrixLinearNs1734 (A 1 R) (Matrix.of h) ∧ MatrixLinearNs1734 (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, CoreArithmeticNs1322 (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, IsComplexAnalyticEqPred180 (matrix_linear_prop_of_prime_lem_26 (h k)) 2 (matrix_linear_prop_of_prime_lem_26 (N j))) ∧ (∀ j, IsComplexAnalyticEqPred180 (matrix_linear_prop_of_prime_lem_26 (h k)) 0 (matrix_linear_prop_of_prime_lem_26 (h j))) ∧
        ∀ i, IsComplexAnalyticEqPred180 (matrix_linear_prop_of_prime_lem_26 (h k)) (l k i) (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def IsAbsExistsPred366 : Prop := ∀ (D : PolynomialRingsNs280) R a (N : Fin a → IsPolynomialRingsEqPred490 D.n ℚ), CoreArithmeticNs1034 D R → IsInjEqZeroPred R N → (∀ j, MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.SchemesCurvesNs116 (sumDef_266 N fun j => I * t j) x y → ArtinGaloisNs3170 (A 3 R) y
def IsLinearRecurrenceIffPred8 : Prop := ∀ n R (Q : CoreArithmeticNs1920 n ℝ) (U : CoreArithmeticNs1920 n ℤ) χ χ', ContainsSpecialLinear R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → MatrixLinearNs2372.ConvexMeasureNs1494 (1 / R) Q χ →
  MatrixLinearNs2372.ConvexMeasureNs1494 (1 / R) ((MatrixLinearNs2372.matrixMatrixDef_80 U)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 U) χ' → ∀ i j, |U i j| ≤ A 1 R
def IsComplexAnalyticExistsPred74 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ R 𝔉 c P, ContainsSpecialLinear R → D.n ≤ R → MatrixLinearNs1282 R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 𝔉 (arithmeticAction γ y) ∧ ArtinGaloisNs3170 R (arithmeticAction γ y)) → PureShimuraBounds.F.IsCardAbsExistsPred4 D θ 𝔉 c → PureShimuraBounds.F.IsCardAbsExistsPred4 D θ (D.PolynomialRingsNs6 P (1 / R)) fun δ e => A 3 R * c δ e
def IsIdealNcardEventuallyPred : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → IsPolynomialRingsEqPred490 D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → matrixDef_346 D.n q) S₀ S₁, ContainsSpecialLinear b → D.n ≤ b → ConvexMeasureNs2114 M y T → AnalyticOnNhd ℂ g (MatrixLinearNs2108 a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (MatrixLinearNs2108 a)) →
  (∀ z ∈ MatrixLinearNs2108 a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ CoreArithmeticNs2402 D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  ContInjCardStruct (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  PureShimuraBounds.F.IsCardAbsExistsPred4 D θ (· ∈ y '' MatrixLinearNs2108 a) fun δ e => absDef_436 (D.n ^ 2 + 40) (δ + e + b)
def IsMatrixLinearEqPred862 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ s (ζ : V s) F b, PolynomialRingsNs1454 ζ F → CoreArithmeticNs1034 D b → ArtinGaloisNs142 D M θ ζ b →
  ∀ P, MatrixLinearNs1282 b P → PureShimuraBounds.F.IsCardAbsExistsPred4 D θ (D.PolynomialRingsNs6 P (1 / b)) (deriv_dvd_lem D.n (artinGaloisDef (IsCombinatoricsGraphLePred60 F) b))
def MvpolyPolyCoeffStruct60 : Prop := ∀ (D : PolynomialRingsNs280) (K : MatrixLinearNs826.CoreArithmeticNs812 D) M b k r (θ : IsPolynomialRingsEqPred490 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), ContainsSpecialLinear b → ConvexMeasurePermNs D.L b → IsPolynomialRingsEqPred380 D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.ArtinGaloisNs1316 M k (θ · i)) →
  (∀ j f, D.ArtinGaloisNs1316 M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ tensorPower b ‖y‖ ∧ 1 ≤ tensorPower b ‖y‖ * ‖θ y‖) → let W := MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 fun i x => θ x (J i)
  D.ArtinGaloisNs1316 M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → matrixDef_346 D.n q), ∃ G' S₀ S₁, MatrixLinearNs718 D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def IsMatrixLinearEqPred912 : Prop := ∀ (D : PolynomialRingsNs280) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → matrixDef_346 D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), ContainsSpecialLinear b → M ∣ M' → O' ⊆ O → MatrixLinearNs718 D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ tensorPower b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → MatrixLinearNs718 D M' b' O' ψ' G G' S₀ S₁
def IsAbsExistsPred346 : Prop := ∀ D : PolynomialRingsNs280, ∃ K, ∀ᶠ b in atTop, CoreArithmeticNs1034 D b ∧ IsPolynomialRingsEqPred380 D K b
def IsComplexAnalyticIffPred6 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, ArtinGaloisNs142 D M θ ζ b
def IsComplexAnalyticEqPred220 : Prop := IsMatrixLinearEqPred862 → IsComplexAnalyticExistsPred18 → IsAbsExistsPred346 → IsComplexAnalyticIffPred6 → PureShimura.IsArtinGaloisExistsPred504 → PureShimura.IsAbsExistsPred70 → IsArtinGaloisExistsPred76
def IsMvpolyPolyIdealExistsPred54 (F : ℕ → ℕ) : Prop := ∀ D R b, ArtinGaloisNs818 D R → F R ≤ b → CoreArithmeticNs1034 D b ∧ ∃ K : MatrixLinearNs826.CoreArithmeticNs812 D, IsArtinGaloisEqPred1018 ℂ b K.B ∧ IsPolynomialRingsEqPred380 D K b
def IsComplexAnalyticExistsPred60 (F : ℕ → ℕ) : Prop := IsSubmodulePropPred4 fun D C M R => ∃ ζ : ℂ, PolynomialRingsNs410 (F R) ζ ∧ ∀ b, F R ≤ b → ArtinGaloisNs142 D M (C.θ M) ![ζ] b

end PureShimuraBounds.PolynomialRingsNs120
