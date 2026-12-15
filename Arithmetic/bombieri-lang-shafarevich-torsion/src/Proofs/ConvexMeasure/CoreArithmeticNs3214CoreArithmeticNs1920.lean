import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev CoreArithmeticNs1920 (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def mvpoly_poly_tot_deg_le_lem_236 (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def val_lt_lem_128 (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def MatrixLinearNs1444 (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def IsConvexMeasureEqPred100 (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def matrix_linear_eq_lem_128 (A : E n →L[ℝ] E n) : CoreArithmeticNs1920 n := Matrix.of fun i j => A (Pi.single j 1) i
def norm_sum_le_lem (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + MatrixLinearNs1444 n ∘L X ∘L MatrixLinearNs1444 n)

def pull (A : E n →L[ℝ] E n) (g : CoreArithmeticNs1920 n) : CoreArithmeticNs1920 n := (matrix_linear_eq_lem_128 A)ᵀ * g * (matrix_linear_eq_lem_128 A).map (starRingEnd ℂ)

def core_arithmetic_eq_zero_lem_70 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def polynomialRingsDef_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure ConvexMeasureNs1070 (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  deg_prod_eq_lem : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  complexAnalyticDef_42 : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  matrixLinearDef_166 : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  prop_fld_1552 : ∀ X, i X deg_prod_eq_lem = 0
  cyc : ∀ W : Submodule ℂ V, deg_prod_eq_lem ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  prop_fld_1386 : ∀ A, Γ A deg_prod_eq_lem = deg_prod_eq_lem
  prop_fld_206 : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  polynomial_rings_eq_lem_5644 : ∀ ξ u v, q (e ξ u) v = q u (e (val_lt_lem_128 ξ) v)
  sumDef_142 : ∀ X u v, q (i X u) v = q u (i X v)
  prop_fld_504 : ∀ u v, starRingEnd ℂ (q u v) = q v u
  convex_measure_eq_lem_2000 : q ((List.ofFn fun j => e (mvpoly_poly_tot_deg_le_lem_236 j)).prod deg_prod_eq_lem) ((List.ofFn fun j => e (mvpoly_poly_tot_deg_le_lem_236 j)).prod deg_prod_eq_lem) = 1

namespace ConvexMeasureNs1070
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

def top : V := (List.ofFn fun j => G.e (mvpoly_poly_tot_deg_le_lem_236 j)).prod G.deg_prod_eq_lem
def a (j : Fin n) : V →L[ℂ] V := G.e (mvpoly_poly_tot_deg_le_lem_236 j)
def b (j : Fin n) : V →L[ℂ] V := G.e (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j))
def core_arithmetic_iff_lem_206 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def convexMeasureDef_82 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.core_arithmetic_iff_lem_206 (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.convexMeasureDef_82 (Pi.single j 1)
def deriv_sum_eq_of_coeff_lem (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (mvpoly_poly_tot_deg_le_lem_236 j ∘L X) * G.a' j + G.e (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) ∘L X) * G.b' j)
def sumDef_80 (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) * G.a' j
def sumDef_116 (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) ∘L norm_sum_le_lem X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : CoreArithmeticNs1920 n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : CoreArithmeticNs1920 n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : CoreArithmeticNs1920 n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : CoreArithmeticNs1920 n) : V →L[ℂ] V := sumDef_8 n (G.T g)
def IsConvexMeasureEqPred38 (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def sumDef_238 (f : E n → V) (y : E n) : V := ∑ j, G.a j (core_arithmetic_eq_zero_lem_70 j f y)
def matrixLinearDef_544 (f : E n → V) (y : E n) : V := ∑ j, G.b j (polynomialRingsDef_2 j f y)
def IsConvexMeasureEqPred148 (f : E n → V) (y : E n) : V := G.sumDef_238 f y + G.matrixLinearDef_544 f y

end ConvexMeasureNs1070

def IsConvexMeasurePropPred8 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : ConvexMeasureNs1070 n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : ConvexMeasureNs1070 n V), p n V G

def IsConvexMeasureExistsPred104 : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (ConvexMeasureNs1070 n (Fin m → ℂ))

def IsContDetNormEqPred : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, IsConvexMeasureEqPred100 A → G.Γ A G.top = (matrix_linear_eq_lem_128 A).det • G.top ∧ A.det = ‖(matrix_linear_eq_lem_128 A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.core_arithmetic_iff_lem_206 (A w) = G.core_arithmetic_iff_lem_206 w * G.Γ A) ∧ ∀ B g, IsConvexMeasureEqPred100 B → pull (A ∘L B) g = pull B (pull A g)

def IsSumEqZeroPred20 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.core_arithmetic_iff_lem_206 w + G.core_arithmetic_iff_lem_206 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.convexMeasureDef_82 w + G.convexMeasureDef_82 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.IsConvexMeasureEqPred38 (G.core_arithmetic_iff_lem_206 w) (G.convexMeasureDef_82 w) ∧
    G.core_arithmetic_iff_lem_206 w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.deriv_sum_eq_of_coeff_lem X * G.e ξ - G.e ξ * G.deriv_sum_eq_of_coeff_lem X = G.e (ξ ∘L X)) ∧ (∀ X, G.deriv_sum_eq_of_coeff_lem X G.deg_prod_eq_lem = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.deriv_sum_eq_of_coeff_lem X = G.deriv_sum_eq_of_coeff_lem X' * G.Γ A ∧
    (IsConvexMeasureEqPred100 A → G.Γ A * G.sumDef_80 X = G.sumDef_80 X' * G.Γ A ∧ G.Γ A * G.sumDef_116 X = G.sumDef_116 X' * G.Γ A)) ∧
  G.N = -I • G.deriv_sum_eq_of_coeff_lem (MatrixLinearNs1444 n) ∧ G.h = G.deriv_sum_eq_of_coeff_lem (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, ConvexMeasureNs1494 G.N (G.a j) 1 ∧ ConvexMeasureNs1494 G.N (G.b j) (-1) ∧ ConvexMeasureNs1494 G.N (G.a' j) (-1) ∧ ConvexMeasureNs1494 G.N (G.b' j) 1 ∧
    ConvexMeasureNs1494 G.h (G.a j) 1 ∧ ConvexMeasureNs1494 G.h (G.b j) 1 ∧ ConvexMeasureNs1494 G.h (G.a' j) (-1) ∧ ConvexMeasureNs1494 G.h (G.b' j) (-1)) ∧
  G.IsConvexMeasureEqPred38 G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, ConvexMeasureNs1494 G.N (G.sumDef_80 X) (-2) ∧ G.IsConvexMeasureEqPred38 (G.sumDef_80 X) (G.sumDef_116 X) ∧
    -I • G.deriv_sum_eq_of_coeff_lem (MatrixLinearNs1444 n ∘L X - X ∘L MatrixLinearNs1444 n) = (2 : ℂ) • (G.sumDef_80 X + G.sumDef_116 X)

def IsDetNeZeroPred2 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∀ g : CoreArithmeticNs1920 n, g.PosDef → TensorLiouvilleStruct50 (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.IsConvexMeasureEqPred38 (G.L g) (-G.L g) ∧ G.IsConvexMeasureEqPred38 (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, IsConvexMeasureEqPred100 A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def convexMeasureDef_628 (g : CoreArithmeticNs1920 n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def IsDetNormNeZeroPred : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, IsConvexMeasureEqPred100 A → A.det = ‖(matrix_linear_eq_lem_128 A).det‖ ^ 2 ∧ (∀ w, A w = matrix_linear_eq_lem_128 A *ᵥ w) ∧
    (∀ B, matrix_linear_eq_lem_128 (A ∘L B) = matrix_linear_eq_lem_128 A * matrix_linear_eq_lem_128 B) ∧ (∀ X, norm_sum_le_lem (A ∘L X) = A ∘L norm_sum_le_lem X ∧ norm_sum_le_lem (X ∘L A) = norm_sum_le_lem X ∘L A) ∧ norm_sum_le_lem A = 0 ∧
    ∀ g : CoreArithmeticNs1920 n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, convexMeasureDef_628 (pull A g) w = convexMeasureDef_628 g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : CoreArithmeticNs1920 n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, IsConvexMeasureEqPred100 A ∧ IsConvexMeasureEqPred100 A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), norm_sum_le_lem (a • X + Y) = a • norm_sum_le_lem X + norm_sum_le_lem Y ∧ norm_sum_le_lem (norm_sum_le_lem X) = norm_sum_le_lem X

def IsConvexMeasureNeZeroPred8 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∀ g : CoreArithmeticNs1920 n, g.PosDef → IsTensorLiouvilleEqZeroPred2 n (G.T g) ∧ G.IsConvexMeasureEqPred38 (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def IsConvexMeasureLePred144 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => ∀ (g : CoreArithmeticNs1920 n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, convexMeasureDef_628 g (norm_sum_le_lem X w) ≤ c ^ 2 * convexMeasureDef_628 g w) → ∀ u,
    (G.q (G.sumDef_80 X u) (G.σ g (G.sumDef_80 X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def IsConvexMeasureIffPred20 : Prop := IsConvexMeasurePropPred8 fun n _ _ _ _ G => IsTensorLiouvilleEqZeroPred2 n (G.N - G.h) ∧ IsTensorLiouvilleEqZeroPred2 n (G.N + G.h) ∧
  (∀ u, card_abs_prod_le_lem n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, card_abs_prod_le_lem n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → card_abs_prod_le_lem n 1 (G.N + G.h) u = u → u = G.core_arithmetic_iff_lem_206 (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.core_arithmetic_iff_lem_206 w G.top) = w j • G.top ∧ G.b' j (G.core_arithmetic_iff_lem_206 w G.top) = 0) ∧
  (∀ X, card_abs_prod_le_lem n 1 (G.N - G.h) (G.sumDef_80 X G.top) = G.sumDef_80 X G.top ∧ card_abs_prod_le_lem n 1 (G.N + G.h) (G.sumDef_80 X G.top) = G.sumDef_80 X G.top ∧
    (G.sumDef_80 X G.top = 0 → norm_sum_le_lem X = 0)) ∧
  ∀ (g : CoreArithmeticNs1920 n) w, G.L g (G.core_arithmetic_iff_lem_206 w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def IsConvexMeasureEqZeroPred2 : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.sumDef_238 f) y ∧ ContDiffAt ℝ ∞ (G.matrixLinearDef_544 f) y ∧ G.IsConvexMeasureEqPred148 (G.IsConvexMeasureEqPred148 f) y = 0 ∧ G.matrixLinearDef_544 (G.matrixLinearDef_544 f) y = 0 ∧
  G.N (G.IsConvexMeasureEqPred148 f y) - G.IsConvexMeasureEqPred148 (fun z => G.N (f z)) y = G.sumDef_238 f y - G.matrixLinearDef_544 f y ∧
  G.N (G.sumDef_238 f y) - G.sumDef_238 (fun z => G.N (f z)) y = G.sumDef_238 f y ∧
  G.N (G.matrixLinearDef_544 f y) - G.matrixLinearDef_544 (fun z => G.N (f z)) y = -G.matrixLinearDef_544 f y ∧
  G.h (G.IsConvexMeasureEqPred148 f y) - G.IsConvexMeasureEqPred148 (fun z => G.h (f z)) y = G.IsConvexMeasureEqPred148 f y ∧
  (∀ X, G.i X (G.IsConvexMeasureEqPred148 f y) + G.IsConvexMeasureEqPred148 (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.IsConvexMeasureEqPred148 (fun z => φ z • f z) y = φ y • G.IsConvexMeasureEqPred148 f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.IsConvexMeasureEqPred148 (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.IsConvexMeasureEqPred148 f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.matrixLinearDef_544 (fun z => φ z • f z) y = φ y • G.matrixLinearDef_544 f y + ∑ k, polynomialRingsDef_2 k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.matrixLinearDef_544 (fun z => G.core_arithmetic_iff_lem_206 (W z) (f z)) y + G.core_arithmetic_iff_lem_206 (W y) (G.matrixLinearDef_544 f y) = G.sumDef_80 (fderiv ℝ W y) (f y) ∧
    G.matrixLinearDef_544 (fun z => G.sumDef_80 (fderiv ℝ W z) (f z)) y = G.sumDef_80 (fderiv ℝ W y) (G.matrixLinearDef_544 f y)

def IsDerivEqPred10 : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.IsConvexMeasureEqPred148 (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.IsConvexMeasureEqPred148 f (τ y))

def ConvexMeasureNs42 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def sqrtNormIntegralDef {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def IsIntegralEqPred2 : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), ConvexMeasureNs42 K f → ConvexMeasureNs42 K' f' →
  ∫ y, G.q (G.IsConvexMeasureEqPred148 f y) (f' y) = -∫ y, G.q (f y) (G.IsConvexMeasureEqPred148 f' y)

def IsContIntegrableMeasurableLePred2 : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → ConvexMeasureNs42 K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → sqrtNormIntegralDef u ≤ (∫ z, m z ∂ν) * sqrtNormIntegralDef f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    ConvexMeasureNs42 (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure ConvexMeasureNs466 (κ : E n → ℝ) : Prop where
  test : ConvexMeasureNs42 (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  IsAbsExistsPred256 : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def integralDef_4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def ConvexMeasureNs1070.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def IsConvexMeasureExistsPred84 : Prop := (∀ n, ∃ κ : E n → ℝ, ConvexMeasureNs466 κ) ∧ IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ κ, ConvexMeasureNs466 κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), ConvexMeasureNs42 K f → ConvexMeasureNs42 (cthickening ε K) (integralDef_4 κ ε f) ∧ ConvexMeasureNs42 (cthickening ε K) (G.hom κ ε f) ∧
    sqrtNormIntegralDef (integralDef_4 κ ε f) ≤ sqrtNormIntegralDef f ∧ sqrtNormIntegralDef (G.hom κ ε f) ≤ C * ε * sqrtNormIntegralDef f ∧ ConvexMeasureNs42 K (G.IsConvexMeasureEqPred148 f) ∧ G.IsConvexMeasureEqPred148 (integralDef_4 κ ε f) = integralDef_4 κ ε (G.IsConvexMeasureEqPred148 f) ∧
    integralDef_4 κ ε f - f = G.IsConvexMeasureEqPred148 (G.hom κ ε f) + G.hom κ ε (G.IsConvexMeasureEqPred148 f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), ConvexMeasureNs42 K' f' → integralDef_4 κ ε (c • f + f') = c • integralDef_4 κ ε f + integralDef_4 κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (integralDef_4 κ ε f y) (f' y) = ∫ y, G.q (f y) (integralDef_4 κ ε f' y)

def IsDerivNormExistsPred4 : Prop := IsConvexMeasurePropPred8 fun n V _ _ _ G => ∀ κ : E n → ℝ, ConvexMeasureNs466 κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), ConvexMeasureNs42 K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), ConvexMeasureNs42 K f →
    sqrtNormIntegralDef (G.IsConvexMeasureEqPred148 fun y => b y (integralDef_4 κ ε f y) - integralDef_4 κ ε (fun z => b z (f z)) y) ≤ C * sqrtNormIntegralDef f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), ConvexMeasureNs42 K f → sqrtNormIntegralDef (G.IsConvexMeasureEqPred148 (integralDef_4 κ ε f)) ≤ C * sqrtNormIntegralDef f ∧
    ∀ y, ‖integralDef_4 κ ε f y‖ ≤ C * sqrtNormIntegralDef f ∧ ‖fderiv ℝ (integralDef_4 κ ε f) y‖ ≤ C * sqrtNormIntegralDef f

def IsDiffOnDiffTendstoEventuallyPred : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖polynomialRingsDef_2 j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end ProjectiveVarieties.CoreArithmeticNs3214
