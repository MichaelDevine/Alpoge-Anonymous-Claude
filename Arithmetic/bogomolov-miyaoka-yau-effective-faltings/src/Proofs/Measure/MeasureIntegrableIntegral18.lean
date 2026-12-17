import Proofs.Measure.MeasureIntegrableIntegral13

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

def aux_sym_14 {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def complexDerivDef_41 {n N : ℕ} (χ : AuxStruct22 n → AuxStruct22 N) (t : AuxStruct22 n) : Fin (n + 1) → AuxStruct22 N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (aux_decl_1015 j)

def sum_aux_7 : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → AuxStruct22 N, (k.factorial : ℝ) * aux_decl_156 B = aux_sym_1914 (aux_sym_14 B) ∧ (0 < aux_decl_156 B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, aux_decl_156 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * aux_decl_156 B) ∧
  ∀ y : AuxStruct22 N, y ≠ 0 → (∀ V : Fin k → AuxStruct22 N,
      aux_decl_156 (Fin.cons y V : Fin (k + 1) → AuxStruct22 N) ≤ aux_sym_1914 y ^ (k + 1) * ((∑ j, aux_decl_566 y (V j)) / k) ^ k) ∧
    ∀ V, aux_sym_3547 (fun z => Real.log (aux_sym_1914 z)) y V = aux_decl_566 y V ∧ 0 ≤ aux_decl_566 y V ∧ aux_decl_566 y V ≤ aux_sym_1914 V / aux_sym_1914 y ∧
      ∀ c a : ℂ, c ≠ 0 → aux_decl_566 (c • y) (c • V + a • y) = aux_decl_566 y V

def complexDef_582 : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.aux_sym_8060, ∀ V,
    C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.aux_sym_8060, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.aux_sym_8060 ∧ ∀ V, C.AuxNs410 y V → C.AuxNs410 (c • y) V) ∧
    (∃ V : Fin n → AuxStruct22 N, C.AuxNs564 y (Fin.cons y V)) ∧
    (∀ B, C.AuxNs564 y B → ∀ V, C.AuxNs410 y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → AuxStruct22 N, C.AuxNs564 y (Fin.cons y V) → ∃ χ : AuxStruct22 n → AuxStruct22 N, AnalyticAt ℂ χ 0 ∧
      complexDerivDef_41 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.AuxNs564 (χ t) (complexDerivDef_41 χ t)) ∧
    ∀ (χ : AuxStruct22 n → AuxStruct22 N) (t₀ : AuxStruct22 n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.AuxNs564 (χ t) (complexDerivDef_41 χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.aux_sym_8060] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def AuxNs4333 : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.AuxNs4021 K

def aux_decl_748 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), auxDef_262 φ →
  (∃ H : AuxStruct22 N → Fin N → Fin N → ℂ, ContinuousOn H C.aux_sym_8060 ∧ ∀ y ∈ C.aux_sym_8060, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.aux_sym_198 δ φ y V = aux_sym_1413 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.aux_sym_8060, |φ y| ≤ b ∧ ∀ V, |C.aux_sym_198 δ φ y V| ≤ b * aux_decl_566 y V ∧ |aux_sym_3547 φ y V| ≤ b * aux_decl_566 y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.aux_sym_198 δ φ (c • y) (c • V + a • y) = C.aux_sym_198 δ φ y V) ∧
  (∀ (X : ℂ → AuxStruct22 N) (B : ℂ → Fin (n + 1) → AuxStruct22 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.AuxNs564 (X t) (B t)) → ContDiffAt ℝ 2 (fun t => aux_sym_1459 δ φ (X t) (B t)) z ∧
      aux_sym_3547 (fun t => aux_sym_1459 δ φ (X t) (B t)) z 1 = C.aux_sym_198 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → AuxStruct22 N) (B : ℂ → Fin (n + 1) → AuxStruct22 N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (B z)) →
      C.integralComplexDerivDef_2 δ φ X = Real.circleAverage (fun z => aux_sym_1459 δ φ (X z) (B z)) 0 1 - aux_sym_1459 δ φ (X 0) (B 0)

def integrableIntegralComplexDef : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → AuxStruct22 N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (ball a s) → ∫ z in ball a s, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) ≤ L →
    s ^ 2 * (aux_sym_1914 (deriv X a) / aux_sym_1914 (X a)) ≤ b * ∫ z in ball a s, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)

def integralComplexDerivDef : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), auxDef_262 φ → ∃ b, ∀ x X,
  C.AuxNs331 x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.AuxNs331 x (fun z => X (r * z)) ∧
    aux_sym_1195 (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) ∧
    |C.integralComplexDerivDef_2 δ φ X - C.integralComplexDerivDef_2 δ φ fun z => X (r * z)| ≤ b * aux_sym_1195 X * (-Real.log r)

def complexDistDef_26 : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), AuxNs627 f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, AuxNs627 g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def matrixComplexDistDef : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), AuxNs627 P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, AuxNs627 U ∧ AuxNs627 W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def complexDistDef_13 : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → AuxStruct22 N), AuxNs627 X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.auxDef_5547 T (fun z => X (r * z)) B L

def auxDef_12613 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (D : ℝ), auxDef_262 φ →
  x ∈ C.aux_sym_8060 → C.derivDef x D → C.AuxNs337 δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.complexDef_7 δ φ ε x X ∧
    ε * (1 + aux_sym_1195 X) ≤ η ∧ C.integralComplexDerivDef_2 δ φ X ≤ D

def AuxNs315 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (ε : ℝ) (X : ℂ → AuxStruct22 N),
  auxDef_262 φ → 0 < ε → C.complexDef_7 δ φ ε x X →
    ∃ Y, AuxNs627 Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.aux_sym_8060

def complexDistDef_6 : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def AuxNs5704 : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def auxDef_5648 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.auxDef_5547 T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.auxDef_5547 T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (exp (η z) • X z) = 1) ∧ aux_sym_1195 (fun z => exp (η z) • X z) ≤ aux_sym_1195 X

def AuxNs5881 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), C.auxDef_8313 δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.mvpolyMatrixComplexDef_14 δ φ e σ c

def matrixComplexAnalyticDef : Prop := ∀ (N R : ℕ) (c : AuxStruct22 N → Fin R → Fin R → ℂ) (S : Set (AuxStruct22 N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → AuxStruct22 N) (η : ℂ → AuxStruct22 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * aux_decl_566 (X z) (deriv X z) ≤ aux_sym_3547 (fun t => Real.log (aux_sym_1413 (Matrix.of (c (X t))) (η t))) z 1

def sumDef_187 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), C.auxDef_8313 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.auxDef_5547 T X B L → (∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) → ∃ b : ℂ → Fin n → AuxStruct22 N, integralComplexDerivDef_12 T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.aux_sym_198 δ φ (X z) (b z j) ≤ n ∧ ∑ j, aux_decl_566 (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ aux_decl_156 (Fin.cons (X z) (b z) : Fin (n + 1) → AuxStruct22 N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => aux_decl_566 (X t) (t • b t j)) z 1 ≤ A * (1 + aux_sym_1195 X)

def AuxStruct121 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) → AuxStruct22 N, ∀ y B L, C.AuxNs564 y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : AuxStruct22 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.aux_sym_8060 ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def complexDistDef_7 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.auxDef_5547 T X B L →
  integralComplexDerivDef_12 T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs410 (X z) (V z)) → ∃ Y, C.aux_decl_738 ρ T' X V Y

def eventuallyNhdsDef_4 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (ρ T : ℝ), auxDef_262 φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.auxDef_5547 T X B L → integralComplexDerivDef_12 T V → C.aux_decl_738 ρ T X V Y →
    CircleIntegrable (fun t => C.integralComplexDerivDef_2 δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.integralComplexDerivDef_2 δ φ (Y t)) 0 s ≤
      C.integralComplexDerivDef_2 δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.aux_sym_198 δ φ (X z) (V z)) 0 1 + η)

def integralComplexDerivDef_10 {N : ℕ} (X V : ℂ → AuxStruct22 N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (aux_sym_1914 (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / aux_sym_1914 (X z)) • deriv X z) -
    aux_decl_566 (X z) (V z) * aux_sym_1914 (deriv X z)) / aux_sym_1914 (X z)

def integralComplexDerivDef_8 : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.auxDef_5547 T X B L → integralComplexDerivDef_12 T V → C.aux_decl_738 ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) 0 s ≤ aux_sym_1195 X + s ^ 2 * (integralComplexDerivDef_10 X V a + η)

def integralComplexDerivDef_7 : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → AuxStruct22 N) (A : ℝ), integralComplexDerivDef_12 T X → integralComplexDerivDef_12 T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1 ∧ aux_decl_566 (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    integralComplexDerivDef_10 X V a ≤ (∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => aux_decl_566 (X t) (V t)) z 1) + 2 * A * aux_sym_1195 X

def auxDef_1333 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), 0 ≤ δ → C.auxDef_8313 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.auxDef_5547 T X B L → C.AuxNs331 x X →
    (∀ Y, C.AuxNs331 x Y → C.aux_sym_5421 δ φ ε Y ≤ C.aux_sym_5421 δ φ ε X + θ) →
      -C.integralComplexDerivDef_2 δ φ X - A * ε * (1 + aux_sym_1195 X) - η ≤ φ x

def auxDef_9870 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (D : ℝ), 0 ≤ δ →
  C.auxDef_8313 δ φ → x ∈ C.aux_sym_8060 → C.derivDef x D → C.AuxNs337 δ x → -D ≤ φ x

end aux_sym_5167.AuxNs5459
