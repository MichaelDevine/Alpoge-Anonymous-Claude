import Proofs.MatrixLinear.HyperbolicClassesDerivSumEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

def mvpolyPolyMvpolyDef {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def derivDef_128 {n N : ℕ} (χ : Space2 n → Space2 N) (t : Space2 n) : Fin (n + 1) → Space2 N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (convexMeasureDef_898 j)

def CoreArithmeticStruct482 : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → Space2 N, (k.factorial : ℝ) * matrixMatrixDef_4 B = matrixNormSumDef (mvpolyPolyMvpolyDef B) ∧ (0 < matrixMatrixDef_4 B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, matrixMatrixDef_4 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * matrixMatrixDef_4 B) ∧
  ∀ y : Space2 N, y ≠ 0 → (∀ V : Fin k → Space2 N,
      matrixMatrixDef_4 (Fin.cons y V : Fin (k + 1) → Space2 N) ≤ matrixNormSumDef y ^ (k + 1) * ((∑ j, matrixNormDef y (V j)) / k) ^ k) ∧
    ∀ V, derivDef_60 (fun z => Real.log (matrixNormSumDef z)) y V = matrixNormDef y V ∧ 0 ≤ matrixNormDef y V ∧ matrixNormDef y V ≤ matrixNormSumDef V / matrixNormSumDef y ∧
      ∀ c a : ℂ, c ≠ 0 → matrixNormDef (c • y) (c • V + a • y) = matrixNormDef y V

def IsMvpolyPolyCompactIffPred : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V,
    C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.matrix_linear_nonempty_lem_12, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.matrix_linear_nonempty_lem_12 ∧ ∀ V, C.ConvexMeasureConeNs6 y V → C.ConvexMeasureConeNs6 (c • y) V) ∧
    (∃ V : Fin n → Space2 N, C.IsFrame y (Fin.cons y V)) ∧
    (∀ B, C.IsFrame y B → ∀ V, C.ConvexMeasureConeNs6 y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → Space2 N, C.IsFrame y (Fin.cons y V) → ∃ χ : Space2 n → Space2 N, AnalyticAt ℂ χ 0 ∧
      derivDef_128 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.IsFrame (χ t) (derivDef_128 χ t)) ∧
    ∀ (χ : Space2 n → Space2 N) (t₀ : Space2 n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.IsFrame (χ t) (derivDef_128 χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.matrix_linear_nonempty_lem_12] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def ArtinGaloisNs2006 : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.ArtinGaloisNs1820 K

def IsContMatrixAbsExistsPred2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), IsMatrixLinearNeZeroPred2 φ →
  (∃ H : Space2 N → Fin N → Fin N → ℂ, ContinuousOn H C.matrix_linear_nonempty_lem_12 ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.sum_eq_lem_32 δ φ y V = convexMeasureDef_116 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.matrix_linear_nonempty_lem_12, |φ y| ≤ b ∧ ∀ V, |C.sum_eq_lem_32 δ φ y V| ≤ b * matrixNormDef y V ∧ |derivDef_60 φ y V| ≤ b * matrixNormDef y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.sum_eq_lem_32 δ φ (c • y) (c • V + a • y) = C.sum_eq_lem_32 δ φ y V) ∧
  (∀ (X : ℂ → Space2 N) (B : ℂ → Fin (n + 1) → Space2 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.IsFrame (X t) (B t)) → ContDiffAt ℝ 2 (fun t => logDef_16 δ φ (X t) (B t)) z ∧
      derivDef_60 (fun t => logDef_16 δ φ (X t) (B t)) z 1 = C.sum_eq_lem_32 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → Space2 N) (B : ℂ → Fin (n + 1) → Space2 N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (B z)) →
      C.derivLogNormDef δ φ X = Real.circleAverage (fun z => logDef_16 δ φ (X z) (B z)) 0 1 - logDef_16 δ φ (X 0) (B 0)

def IsDiffOnDiffIntegrableExistsPred : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → Space2 N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (ball a s) → ∫ z in ball a s, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) ≤ L →
    s ^ 2 * (matrixNormSumDef (deriv X a) / matrixNormSumDef (X a)) ≤ b * ∫ z in ball a s, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)

def IsDerivLogAbsExistsPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), IsMatrixLinearNeZeroPred2 φ → ∃ b, ∀ x X,
  C.MatrixLinearNs106 x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.MatrixLinearNs106 x (fun z => X (r * z)) ∧
    derivIntegralDef (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) ∧
    |C.derivLogNormDef δ φ X - C.derivLogNormDef δ φ fun z => X (r * z)| ≤ b * derivIntegralDef X * (-Real.log r)

def MatrixLinearStruct330 : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), ConvexMeasureAlgebraNs f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, ConvexMeasureAlgebraNs g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def IsMatrixExistsPred : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), ConvexMeasureAlgebraNs P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, ConvexMeasureAlgebraNs U ∧ ConvexMeasureAlgebraNs W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def IsMatrixLinearExistsPred258 : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → Space2 N), ConvexMeasureAlgebraNs X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.IsMatrixLinearEqPred736 T (fun z => X (r * z)) B L

def IsMatrixLinearExistsPred570 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (x : Space2 N) (D : ℝ), IsMatrixLinearNeZeroPred2 φ →
  x ∈ C.matrix_linear_nonempty_lem_12 → C.IsDerivLePred x D → C.CoreArithmeticNs166 δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.IsMvpolyPolyLePred δ φ ε x X ∧
    ε * (1 + derivIntegralDef X) ≤ η ∧ C.derivLogNormDef δ φ X ≤ D

def Regular2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (x : Space2 N) (ε : ℝ) (X : ℂ → Space2 N),
  IsMatrixLinearNeZeroPred2 φ → 0 < ε → C.IsMvpolyPolyLePred δ φ ε x X →
    ∃ Y, ConvexMeasureAlgebraNs Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12

def IsAnalyticExistsPred2 : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def ComplexAnalyticNs162 : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def IsAnalyticExistsPred4 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.IsMatrixLinearEqPred736 T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.IsMatrixLinearEqPred736 T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (exp (η z) • X z) = 1) ∧ derivIntegralDef (fun z => exp (η z) • X z) ≤ derivIntegralDef X

def ArtinGaloisNs2698 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), C.IsMatrixLinearMemPred60 δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.IsMvpolyPolyPropPred76 δ φ e σ c

def IsCompactMatrixDerivExistsPred : Prop := ∀ (N R : ℕ) (c : Space2 N → Fin R → Fin R → ℂ) (S : Set (Space2 N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → Space2 N) (η : ℂ → Space2 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * matrixNormDef (X z) (deriv X z) ≤ derivDef_60 (fun t => Real.log (convexMeasureDef_116 (Matrix.of (c (X t))) (η t))) z 1

def IsExpSumIntegralExistsPred2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), C.IsMatrixLinearMemPred60 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.IsMatrixLinearEqPred736 T X B L → (∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) → ∃ b : ℂ → Fin n → Space2 N, IsAnalyticDerivNormLePred T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.sum_eq_lem_32 δ φ (X z) (b z j) ≤ n ∧ ∑ j, matrixNormDef (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ matrixMatrixDef_4 (Fin.cons (X z) (b z) : Fin (n + 1) → Space2 N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X t) (t • b t j)) z 1 ≤ A * (1 + derivIntegralDef X)

def ComplexAnalyticNs64 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N, ∀ y B L, C.IsFrame y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : Space2 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.matrix_linear_nonempty_lem_12 ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def IsMatrixLinearExistsPred78 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.IsMatrixLinearEqPred736 T X B L →
  IsAnalyticDerivNormLePred T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.ConvexMeasureConeNs6 (X z) (V z)) → ∃ Y, C.ComplexAnalyticStruct8 ρ T' X V Y

def IsIntegrableEventuallyPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (ρ T : ℝ), IsMatrixLinearNeZeroPred2 φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.IsMatrixLinearEqPred736 T X B L → IsAnalyticDerivNormLePred T V → C.ComplexAnalyticStruct8 ρ T X V Y →
    CircleIntegrable (fun t => C.derivLogNormDef δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.derivLogNormDef δ φ (Y t)) 0 s ≤
      C.derivLogNormDef δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) 0 1 + η)

def derivIntegralDef_2 {N : ℕ} (X V : ℂ → Space2 N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (matrixNormSumDef (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / matrixNormSumDef (X z)) • deriv X z) -
    matrixNormDef (X z) (V z) * matrixNormSumDef (deriv X z)) / matrixNormSumDef (X z)

def IsAnalyticIntegrableDerivEventuallyPred : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.IsMatrixLinearEqPred736 T X B L → IsAnalyticDerivNormLePred T V → C.ComplexAnalyticStruct8 ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) 0 s ≤ derivIntegralDef X + s ^ 2 * (derivIntegralDef_2 X V a + η)

def IsAnalyticDerivNormExistsPred : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → Space2 N) (A : ℝ), IsAnalyticDerivNormLePred T X → IsAnalyticDerivNormLePred T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1 ∧ matrixNormDef (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    derivIntegralDef_2 X V a ≤ (∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X t) (V t)) z 1) + 2 * A * derivIntegralDef X

def IsMatrixLinearExistsPred30 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), 0 ≤ δ → C.IsMatrixLinearMemPred60 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.IsMatrixLinearEqPred736 T X B L → C.MatrixLinearNs106 x X →
    (∀ Y, C.MatrixLinearNs106 x Y → C.wittSubspaceDef_534 δ φ ε Y ≤ C.wittSubspaceDef_534 δ φ ε X + θ) →
      -C.derivLogNormDef δ φ X - A * ε * (1 + derivIntegralDef X) - η ≤ φ x

def IsMatrixLinearLePred108 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (x : Space2 N) (D : ℝ), 0 ≤ δ →
  C.IsMatrixLinearMemPred60 δ φ → x ∈ C.matrix_linear_nonempty_lem_12 → C.IsDerivLePred x D → C.CoreArithmeticNs166 δ x → -D ≤ φ x

end Arithmetic2.Hyperbolic
