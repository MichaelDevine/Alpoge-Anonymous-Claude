import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

structure MatrixLinearNs696 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev matrix_linear_eq_lem_166 (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace MatrixLinearNs696
variable (P : MatrixLinearNs696 S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := sumDef_8 P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def supp_coeff_eq_lem_16 : Module.End ℂ S := matrix_linear_eq_lem_166 P.N * P.d - P.d * matrix_linear_eq_lem_166 P.N
def derivDef_8 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.supp_coeff_eq_lem_16)
def IsPolynomialRingsExistsPred102 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.supp_coeff_eq_lem_16)
def d' : Module.End ℂ S := -(matrix_linear_eq_lem_166 P.σ * P.d * matrix_linear_eq_lem_166 P.σ)
def matrixLinearDef_1004 : Module.End ℂ S := -(matrix_linear_eq_lem_166 P.σ * P.IsPolynomialRingsExistsPred102 * matrix_linear_eq_lem_166 P.σ)
def matrixLinearDef_476 : Module.End ℂ S := -(matrix_linear_eq_lem_166 P.σ * P.derivDef_8 * matrix_linear_eq_lem_166 P.σ)
def mvpoly_poly_exists_of_ideal_prime_lem : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure SchemesCurvesNs918 : Prop where
  sl : TensorLiouvilleStruct50 P.L P.Λ P.h
  val_fld_682 : Commute P.N P.L
  val_fld_3842 : Commute P.N P.Λ
  matrixLinearDef_1292 : IsTensorLiouvilleEqZeroPred2 P.n P.T
  val_fld_1368 : MatrixLinearNs42 (matrix_linear_eq_lem_166 P.N) (matrix_linear_eq_lem_166 P.N)
  val_fld_524 : MatrixLinearNs42 (matrix_linear_eq_lem_166 P.L) (matrix_linear_eq_lem_166 P.Λ)
  sq : P.d * P.d = 0
  ArtinGaloisNs1516 : Commute (matrix_linear_eq_lem_166 P.L) P.d
  hd : ConvexMeasureNs1494 (matrix_linear_eq_lem_166 P.h) P.d 1
  CombinatoricsGraphNs1088 : matrix_linear_eq_lem_166 P.N * P.supp_coeff_eq_lem_16 - P.supp_coeff_eq_lem_16 * matrix_linear_eq_lem_166 P.N = P.d
  prop_fld_1966 : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure NormStruct42 (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  norm_exists_fld : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def IsMatrixLinearExistsPred410 : Prop := P.SchemesCurvesNs918 ∧ ∃ J, P.NormStruct42 J

def ConvexMeasureNs724 (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def ConvexMeasureNs1628 : Submodule ℂ (Completion S) where
  carrier := {u | ConvexMeasureNs724 P.d u ∧ ConvexMeasureNs724 P.d' u}
  add_mem' := fun hu core_arithmetic_eq_lem_15176 => ⟨fun s => by rw [inner_add_right, hu.1 s, core_arithmetic_eq_lem_15176.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, core_arithmetic_eq_lem_15176.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def MatrixLinearNs2860 (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def IsTendstoExistsPred (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.derivDef_8, P.IsPolynomialRingsExistsPred102, P.matrixLinearDef_1004, P.matrixLinearDef_476], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def IsFrame {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.ConvexMeasureNs1628

def ArtinGaloisNs1422 (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, matrix_linear_eq_lem_166 y = X * matrix_linear_eq_lem_166 w + matrix_linear_eq_lem_166 w * X

structure MatrixLinearStruct14 (P₀ : MatrixLinearNs696 S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end MatrixLinearNs696

open MatrixLinearNs696

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def matrixDef_164 {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev matrixLinearDef_1188 {r : ℕ} (b : Fin r → Completion S) := matrixDef_164 b b

def sumDef_32 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, matrixDef_164 b b₀ e' i j • b i)

def MatrixLinearStruct88 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : MatrixLinearNs696 S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : MatrixLinearNs696 S), p S P

def IsMatrixLinearMemPred6 : Prop := MatrixLinearStruct88 fun _ _ _ P => P.SchemesCurvesNs918 → MatrixLinearStruct78 P.IsPolynomialRingsExistsPred102 P.matrixLinearDef_476 P.derivDef_8 P.matrixLinearDef_1004 ∧ P.d = P.derivDef_8 + P.IsPolynomialRingsExistsPred102 ∧
  P.d' = P.matrixLinearDef_1004 + P.matrixLinearDef_476 ∧ MatrixLinearNs42 (matrix_linear_eq_lem_166 P.σ) (matrix_linear_eq_lem_166 P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.mvpoly_poly_exists_of_ideal_prime_lem ∧ P.h ∈ P.mvpoly_poly_exists_of_ideal_prime_lem ∧
  ConvexMeasureNs1494 (matrix_linear_eq_lem_166 P.N) P.derivDef_8 1 ∧ ConvexMeasureNs1494 (matrix_linear_eq_lem_166 P.N) P.IsPolynomialRingsExistsPred102 (-1) ∧ ConvexMeasureNs1494 (matrix_linear_eq_lem_166 P.h) P.derivDef_8 1 ∧ ConvexMeasureNs1494 (matrix_linear_eq_lem_166 P.h) P.IsPolynomialRingsExistsPred102 1 ∧
  Commute (matrix_linear_eq_lem_166 P.L) P.derivDef_8 ∧ Commute (matrix_linear_eq_lem_166 P.L) P.IsPolynomialRingsExistsPred102 ∧
  matrix_linear_eq_lem_166 P.Λ * P.IsPolynomialRingsExistsPred102 - P.IsPolynomialRingsExistsPred102 * matrix_linear_eq_lem_166 P.Λ = -I • P.matrixLinearDef_1004 ∧ matrix_linear_eq_lem_166 P.Λ * P.derivDef_8 - P.derivDef_8 * matrix_linear_eq_lem_166 P.Λ = I • P.matrixLinearDef_476 ∧
  (∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∃ y' ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, MatrixLinearNs42 (matrix_linear_eq_lem_166 y) (matrix_linear_eq_lem_166 y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.IsPolynomialRingsExistsPred102 + P.matrixLinearDef_476) u‖ ^ 2 = ‖P.IsPolynomialRingsExistsPred102 u‖ ^ 2 + ‖P.matrixLinearDef_476 u‖ ^ 2 ∧
    ‖(P.derivDef_8 + P.matrixLinearDef_1004) u‖ ^ 2 = ‖P.derivDef_8 u‖ ^ 2 + ‖P.matrixLinearDef_1004 u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.IsPolynomialRingsExistsPred102 + P.matrixLinearDef_476) u‖ ^ 2 ∧ ‖(P.derivDef_8 + P.matrixLinearDef_1004) u‖ = ‖(P.IsPolynomialRingsExistsPred102 + P.matrixLinearDef_476) u‖

def TendstoNormStruct : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), MatrixLinearNs42 X X → (∀ k, MatrixLinearNs42 (matrix_linear_eq_lem_166 (J k)) (matrix_linear_eq_lem_166 (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, ConvexMeasureNs724 X u → MatrixLinearNs2860 X u 0

def IsMatrixLinearIffPred2 : Prop := MatrixLinearStruct88 fun _ _ _ P => P.IsMatrixLinearExistsPred410 →
  (∀ u, (u ∈ P.ConvexMeasureNs1628 ↔ P.IsTendstoExistsPred u) ∧ (u ∈ P.ConvexMeasureNs1628 ↔ ConvexMeasureNs724 (P.IsPolynomialRingsExistsPred102 + P.matrixLinearDef_476) u) ∧ (u ∈ P.ConvexMeasureNs1628 ↔ ConvexMeasureNs724 (P.derivDef_8 + P.matrixLinearDef_1004) u) ∧
    (u ∈ P.ConvexMeasureNs1628 ↔ ConvexMeasureNs724 (P.d + P.d') u)) ∧ ∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∀ u ∈ P.ConvexMeasureNs1628, y.completion u ∈ P.ConvexMeasureNs1628

def IsFinrankNormExistsPred2 : Prop := MatrixLinearStruct88 fun S _ _ P => P.IsMatrixLinearExistsPred410 → FiniteDimensional ℂ P.ConvexMeasureNs1628 ∧
  (∃ b : Fin (Module.finrank ℂ P.ConvexMeasureNs1628) → Completion S, P.IsFrame b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.ConvexMeasureNs1628, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def IsMatrixLinearExistsPred76 : Prop := MatrixLinearStruct88 fun _ _ _ P => P.IsMatrixLinearExistsPred410 → ∀ a ∈ P.ConvexMeasureNs1628ᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.derivDef_8, P.matrixLinearDef_1004), (P.IsPolynomialRingsExistsPred102, P.matrixLinearDef_476)], ConvexMeasureNs724 X.2 a → ∃ u ∈ P.ConvexMeasureNs1628ᗮ, MatrixLinearNs2860 X.1 u a

def IsFinrankMemPred4 : Prop := MatrixLinearStruct88 fun S _ _ P => P.IsMatrixLinearExistsPred410 → ∀ (r : ℕ) (b : Fin r → Completion S), P.IsFrame b →
  r = Module.finrank ℂ P.ConvexMeasureNs1628 ∧ matrixLinearDef_1188 b 1 = 1 ∧
  (∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, (∀ x, matrixLinearDef_1188 b (y * x) = matrixLinearDef_1188 b y * matrixLinearDef_1188 b x ∧ matrixLinearDef_1188 b (x * y) = matrixLinearDef_1188 b x * matrixLinearDef_1188 b y) ∧
    ∀ u, co b (y.completion u) = matrixLinearDef_1188 b y *ᵥ co b u) ∧
  (∀ x x', MatrixLinearNs42 (matrix_linear_eq_lem_166 x) (matrix_linear_eq_lem_166 x') → matrixLinearDef_1188 b x' = (matrixLinearDef_1188 b x)ᴴ) ∧ IsTensorLiouvilleEqZeroPred2 P.n (matrixLinearDef_1188 b P.T) ∧ matrixLinearDef_1188 b P.σ = sumDef_8 P.n (matrixLinearDef_1188 b P.T) ∧
  TensorLiouvilleStruct50 (matrixLinearDef_1188 b P.L) (matrixLinearDef_1188 b P.Λ) (matrixLinearDef_1188 b P.h) ∧
  (∀ u, matrixNormSumDef (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.ConvexMeasureNs1628 → matrixNormSumDef (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.ConvexMeasureNs1628ᗮ)) ∧
  (∀ x β, matrixNormSumDef (matrixLinearDef_1188 b x *ᵥ β) ≤ ‖x‖ ^ 2 * matrixNormSumDef β) ∧
  (∀ X ∈ [P.d, P.derivDef_8, P.IsPolynomialRingsExistsPred102], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, ArtinGaloisNs1422 X y → matrixLinearDef_1188 b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (matrix_linear_eq_lem_166 x) X → X s = 0 → co b (x s : S) = matrixLinearDef_1188 b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.ConvexMeasureNs1628

def IsMatrixLinearPropPred76 (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : MatrixLinearNs696 S) (h_step_hyp_12230 : MatrixLinearNs696 S₀) (_e : S →L[ℂ] S₀) (h_step_hyp_62570 : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (h_step_hyp_54422 : Fin r₀ → Completion S₀), Prop) : Prop :=
  MatrixLinearStruct88 fun S _ _ P => MatrixLinearStruct88 fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.IsMatrixLinearExistsPred410 → P₀.IsMatrixLinearExistsPred410 → P.MatrixLinearStruct14 P₀ e e' →
    P.IsFrame b → P₀.IsFrame b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def IsMatrixLinearExistsPred6 : Prop := IsMatrixLinearPropPred76 fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ matrixDef_164 b₀ b e * matrixDef_164 b b₀ e' = 1 ∧
  matrixDef_164 b b₀ e' * matrixDef_164 b₀ b e = 1 ∧ (matrixDef_164 b b₀ e')ᴴ * matrixLinearDef_1188 b P.σ * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = matrixDef_164 b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (matrixLinearDef_1188 b₀ P₀.σ * (matrixDef_164 b₀ b e * matrixLinearDef_1188 b y * matrixDef_164 b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * sumDef_32 e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, MatrixLinearNs2860 P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, MatrixLinearNs2860 P₀.d ((sumDef_32 e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (ArtinGaloisNs1422 P₀.d (sumDef_32 e e' P.L - P₀.L) → matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.L * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.L ∧
    matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.Λ * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.Λ)

def CoreArithmeticNs152 : Prop := IsMatrixLinearPropPred76 fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => sumDef_32 e e' P.N = P₀.N →
  matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.N * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.N ∧
  (∀ x, Commute (matrix_linear_eq_lem_166 x) P.IsPolynomialRingsExistsPred102 → matrixDef_164 b₀ b e * matrixLinearDef_1188 b x * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ (sumDef_32 e e' x)) ∧
  (∀ s : S, P.IsPolynomialRingsExistsPred102 s = 0 → co b₀ (e s : _) = matrixDef_164 b₀ b e *ᵥ co b s) ∧
  (ArtinGaloisNs1422 P₀.d (sumDef_32 e e' P.L - P₀.L) → matrixDef_164 b b₀ e' = (matrixDef_164 b₀ b e)ᴴ)

structure MatrixLinearStruct86 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, MatrixLinearNs696 (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : MatrixLinearNs696 S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  val_fld_2256 : P₀.IsMatrixLinearExistsPred410
  pack : ∀ t ∈ O, (P t).IsMatrixLinearExistsPred410
  iso : ∀ t ∈ O, (P t).MatrixLinearStruct14 P₀ (e t) (e' t)
  cls : ∀ t ∈ O, ArtinGaloisNs1422 P₀.d (sumDef_32 (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => sumDef_32 (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, ConvexMeasureNs1494 (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, IsExpAbsExistsPred16 (fun t => sumDef_32 (e t) (e' t) (P t).N - sumDef_32 (e s) (e' s) (P s).N -
    (2 : ℂ) • sumDef_32 (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def IsMatrixLinearPropPred6 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (h_step_hyp_44118 : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, MatrixLinearNs696 (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (h_step_hyp_12230 : MatrixLinearNs696 S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (h_step_hyp_62570 : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (h_step_hyp_54422 : Fin r → Completion S₀), Prop) : Prop :=
  TensorLiouvilleStruct46 fun B _ _ _ => MatrixLinearStruct88 fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, MatrixLinearNs696 (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    MatrixLinearStruct86 O P x x' P₀ e e' → (∀ t ∈ O, (P t).IsFrame (b t)) → P₀.IsFrame b₀ → p B O S P x S₀ P₀ e e' r b b₀

def IsContEqPred : Prop := IsMatrixLinearPropPred6 fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def IsMatrixNormExistsPred14 : Prop := IsMatrixLinearPropPred6 fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = matrixLinearDef_1188 (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    MatrixLinearNs2484 IsMatrixEqPred38 P₀.n O (fun t => matrixLinearDef_1188 (b t) (P t).T) θ (fun t => matrixDef_164 b₀ (b t) (e t)) fun t => matrixDef_164 (b t) b₀ (e' t)

end ProjectiveVarieties.CoreArithmeticNs3214
