import Proofs.Measure.MeasureIntegrableIntegral

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701

def aux_sym_317 {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixTraceComplexDef : Prop := ∀ r : ℕ, Function.Bijective (aux_sym_317 (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪aux_sym_317 Y, aux_sym_317 Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖aux_sym_317 (Y * Z)‖ ≤ ‖aux_sym_317 Y‖ * ‖aux_sym_317 Z‖ ∧ ‖aux_sym_317 Yᴴ‖ = ‖aux_sym_317 Y‖ ∧
    ‖aux_sym_317 (Y * Z)‖ ^ 2 = ∑ j, aux_sym_1914 (Y *ᵥ fun i => Z i j) ∧ (∀ β, aux_sym_1914 (Y *ᵥ β) ≤ ‖aux_sym_317 Y‖ ^ 2 * aux_sym_1914 β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖aux_sym_317 Y‖ ≤ r * a

def matrixDetSubmoduleDef_5 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < matrixDetComplexDef_69 x ↔ LinearIndependent ℂ x) ∧ 0 ≤ matrixDetComplexDef_69 x ∧ matrixDetComplexDef_69 x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, matrixDetComplexDef_69 (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * matrixDetComplexDef_69 x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ matrixDetComplexDef_69 x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < matrixDetComplexDef_69 x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = matrixDetComplexDef_69 x)

def matrixComplexNormDef : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), AuxNs1177 T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖aux_sym_317 T‖ ≤ 1 →
    ‖aux_sym_317 (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖aux_sym_317 T‖ ^ 4) * ‖aux_sym_317 N‖ ^ 2 - ‖aux_sym_317 (Tᴴ * N - N * Tᴴ)‖ ^ 2

def matrixSubmoduleComplexDef_2 : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => aux_sym_317 (N a)) →
  aux_sym_317 T ∈ Submodule.span ℂ (Set.range fun a => aux_sym_317 (N a)) → c * ‖aux_sym_317 T‖ ^ 2 ≤ ∑ a, ‖aux_sym_317 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def AuxNs4266 : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  AuxNs1177 T U V ε → (∀ a, Commute T (N a) ∧ ‖aux_sym_317 (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖aux_sym_317 T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪aux_sym_317 (N a), aux_sym_317 (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖aux_sym_317 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖aux_sym_317 T‖ ^ 4)) ≤ matrixDetComplexDef_69 fun b => aux_sym_317 (x b)

def matrixDetComplexDef_23 : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → complexAnalyticEventuallyDef_2 Ψ t₀ κ

def matrixDetLinearMapDef_2 : Prop := ∀ (n d r : ℕ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixLinearMapComplexStruct d r θ →
  ∀ (p : ℕ) (Φ : ℂ → aux_sym_7951 n) (ξ : Fin p → ℂ → aux_sym_7951 n) (η : aux_sym_7951 n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    aux_decl_578 d Φ t₀ → mvpolyDef_82 (Φ t₀) → (∀ a, aux_decl_578 d (ξ a) t₀) → complexDerivCoeffDef Φ η t₀ →
    0 < matrixDetComplexDef_69 (fun a => aux_sym_317 (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖aux_sym_317 (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪aux_sym_317 (N a), aux_sym_317 (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = matrixDetComplexDef_69 (fun a => aux_sym_317 (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖aux_sym_317 ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      complexAnalyticEventuallyDef_2 (fun t => matrixDetComplexDef_69 fun a => aux_sym_317 (θ (Φ t) (ξ a t))) t₀ κ

def matrixLinearMapComplexDef_10 : Prop := ∀ (n d r : ℕ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixLinearMapComplexStruct d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ aux_sym_444 : T → aux_sym_7951 n) (F η η' : aux_sym_7951 n), mvpolyDef_82 F → eventuallyDef_16 d l Φ F →
    eventuallyDef_16 d l ξ η → eventuallyDef_16 d l aux_sym_444 η' →
      Tendsto (fun t => ⟪aux_sym_317 (θ (Φ t) (ξ t)), aux_sym_317 (θ (Φ t) (aux_sym_444 t))⟫_ℂ) l (𝓝 ⟪aux_sym_317 (θ F η), aux_sym_317 (θ F η')⟫_ℂ)

def matrixLinearMapComplexDef_13 : Prop := ∀ (n d r : ℕ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixLinearMapComplexStruct d r θ →
  ∃ c, ComplexNormStruct3 d r c fun F => aux_sym_317 ∘ₗ θ F

def complexNormDef_11 : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), complexAnalyticEventuallyDef_2 Ψ t κ → complexAnalyticEventuallyDef_2 W t κ' →
    complexAnalyticEventuallyDef_2 (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), complexAnalyticEventuallyDef_2 Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    complexAnalyticEventuallyDef_2 (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def complexContinuousDistDef : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → complexAnalyticEventuallyDef_2 Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → complexAnalyticEventuallyDef_2 Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def linearMapComplexEuclideanDef_3 (d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → aux_sym_7951 n) (η : aux_sym_7951 n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, AuxNs2025 d (Φ s)) →
    t ∈ Metric.ball t₀ R → complexDerivCoeffDef Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def complexDef_9 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  ComplexNormStruct3 d r c θ → linearMapComplexEuclideanDef_3 d r c θ

def matrixLinearMapComplexDef_22 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  ComplexNormStruct3 d r c θ → linearMapComplexEuclideanDef_3 d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : aux_sym_7951 n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → AuxNs2025 d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def AuxNs123 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  ComplexNormStruct3 d r c θ → linearMapComplexEuclideanDef_3 d r c θ → ∀ (F ξ aux_sym_444 : aux_sym_7951 n) (g : GL (Fin n) ℂ), AuxNs2025 d F → ξ.IsHomogeneous d →
    aux_sym_444.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val aux_sym_444)⟫_ℂ = ⟪θ F ξ, θ F aux_sym_444⟫_ℂ

def auxDef_210 : Prop := ∀ (n d : ℕ) (Φ : ℕ → aux_sym_7951 n) (g : ℕ → GL (Fin n) ℂ) (F G : aux_sym_7951 n), 3 ≤ d → mvpolyDef_82 F →
  mvpolyDef_82 G → eventuallyDef_16 d atTop Φ F → eventuallyDef_16 d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : aux_sym_7951 n), 1 ≤ d →
  ComplexNormStruct3 d r c θ → AuxNs2025 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : aux_sym_7951 n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def complexNormLogDef_4 : Prop := ∀ (n d : ℕ) (F : aux_sym_7951 n), 3 ≤ d → AuxNs2025 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → aux_sym_7951 n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), AuxNs2932 d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure AuxNs5479 : Prop where
  aux_sym_849 : AuxNs958
  aux_sym_5369 : linearMapComplexInnerProdDef_3
  aux_sym_4354 : linearMapComplexInnerProdDef_5
  aux_sym_10335 : linearMapComplexInnerProdDef
  aux_sym_4995 : linearMapComplexInnerProdDef_4
  aux_sym_3149 : linearMapComplexInnerProdDef_2
  aux_sym_6763 : AuxNs385
  aux_sym_8298 : complexInnerProdNormDef_9
  aux_sym_8015 : AuxNs958 → linearMapComplexInnerProdDef_3 → linearMapComplexInnerProdDef_5 → linearMapComplexInnerProdDef → linearMapComplexInnerProdDef_4 → linearMapComplexInnerProdDef_2 → AuxNs385 → complexInnerProdNormDef_9 → auxDef_520
  aux_sym_10825 : complexInnerProdNormDef_7
  G2 : auxDef_242
  aux_sym_918 : AuxNs347
  aux_sym_3199 : AuxNs347 → complexInnerProdNormDef_5
  aux_sym_7320 : AuxNs347 → complexInnerProdNormDef_2
  aux_sym_2948 : AuxNs347 → complexInnerProdNormDef_6
  aux_sym_2105 : aux_decl_493
  A1 : aux_decl_493 → linearMapComplexAnalyticDef
  A2 : auxDef_12058
  aux_sym_8971 : aux_decl_493 → auxDef_12058 → mvpolyComplexNormDef_4
  aux_sym_705 : aux_decl_493 → auxDef_12058 → auxDef_11785
  aux_sym_8648 : mvpolyMatrixRingHomDef_2
  aux_sym_5345 : aux_decl_493 → mvpolyMatrixRingHomDef_2 → mvpolyMatrixComplexDef_51
  aux_sym_10471 : mvpolyComplexNormDef_4 → mvpolyEvalDef_2
  K1 : AuxNs263
  K2 : AuxNs263 → mvpolySumDef_2
  aux_sym_5953 : AuxNs263 → mvpolySumDef_2 → auxDef_5731
  aux_sym_10644 : AuxNs263 → mvpolyDef_200
  aux_sym_10280 : AuxNs417
  E2 : AuxNs263 → complexProdDef_18
  aux_sym_2639 : AuxNs263 → AuxNs267
  aux_sym_6929 : AuxNs263 → AuxNs417 → complexProdDef_18 → AuxNs267 → auxDef_5332
  aux_sym_3065 : AuxNs263 → mvpolySumDef_2 → auxDef_5731 → mvpolyEvalDef_2 → auxDef_5332 → auxDef_1663
  E6 : AuxNs263 → aux_decl_493 → auxDef_122
  E7 : AuxNs263 → auxDef_5731 → complexInnerProdNormDef_7 → auxDef_242 → auxDef_4910
  aux_sym_10678 : AuxNs263 → AuxNs958 → aux_decl_493 → mvpolyAlgHomComplexDef_15
  N2 : AuxNs263 → AuxNs958 → mvpolyAlgHomComplexDef_15 → aux_sym_223
  T1 : mvpolyDef_200 → auxDef_12058 → aux_sym_223 → aux_sym_318
  aux_sym_1183 : complexInnerProdNormDef_5 → complexInnerProdNormDef_2 → complexInnerProdNormDef_6 → AuxNs100
  aux_sym_6445 : auxDef_520 → auxDef_5731 → mvpolyDef_200 → auxDef_1663 → auxDef_122 → auxDef_4910 → aux_sym_318 → AuxNs100 → aux_decl_493 →
    mvpolyComplexNormDef_4 → auxDef_11785 → matrixLinearMapComplexDef_20
  M0 : matrixTraceComplexDef
  aux_sym_1090 : matrixDetSubmoduleDef_5
  M2 : matrixTraceComplexDef → matrixComplexNormDef
  aux_sym_7414 : matrixTraceComplexDef → matrixSubmoduleComplexDef_2
  aux_sym_9823 : matrixTraceComplexDef → matrixDetSubmoduleDef_5 → matrixComplexNormDef → AuxNs4266
  AuxNs693 : matrixDetComplexDef_23
  AuxNs2628 : matrixTraceComplexDef → aux_decl_493 → linearMapComplexAnalyticDef → AuxNs4266 → matrixDetComplexDef_23 → matrixDetLinearMapDef_2
  AuxNs6376 : matrixTraceComplexDef → aux_decl_493 → linearMapComplexAnalyticDef → matrixLinearMapComplexDef_10
  aux_sym_6446 : matrixTraceComplexDef → aux_decl_493 → matrixDetSubmoduleDef_5 → matrixSubmoduleComplexDef_2 → matrixDetLinearMapDef_2 → matrixLinearMapComplexDef_10 → matrixLinearMapComplexDef_13
  S0 : complexNormDef_11
  S1 : complexNormDef_11 → complexContinuousDistDef
  aux_sym_7370 : complexNormDef_11 → Liouville
  aux_sym_9301 : aux_decl_493 → complexContinuousDistDef → complexDef_9
  aux_sym_448 : aux_decl_493 → mvpolyComplexNormDef_4 → mvpolyMatrixRingHomDef_2 → mvpolyMatrixComplexDef_51 → Liouville → matrixLinearMapComplexDef_22
  aux_sym_7618 : mvpolyMatrixRingHomDef_2 → matrixLinearMapComplexDef_22 → AuxNs123
  aux_sym_8303 : aux_decl_493 → mvpolyComplexNormDef_4 → mvpolyMatrixRingHomDef_2 → mvpolyMatrixComplexDef_51 → auxDef_210
  aux_sym_6087 : aux_decl_493 → mvpolyComplexNormDef_4 → Lift
  AuxNs6806 : aux_decl_493 → mvpolyComplexNormDef_4 → mvpolyMatrixRingHomDef_2 → mvpolyMatrixComplexDef_51 → auxDef_210 → Lift → AuxNs643 → complexNormLogDef_4
  fld_2257 : aux_decl_493 → mvpolyMatrixRingHomDef_2 → auxDef_210 → complexNormLogDef_4 → AuxNs5459

theorem AuxNs5479.aux_sym_41 (R : AuxNs5479) : AuxNs643 := by
  intro n d hd
  have hO := R.aux_sym_8971 R.aux_sym_2105 R.A2
  have hB := R.K2 R.K1
  have hK := R.aux_sym_5953 R.K1 hB
  have hS := R.aux_sym_10644 R.K1
  have hL := R.A1 R.aux_sym_2105
  obtain ⟨r, θ, hθ⟩ := R.aux_sym_6445 (R.aux_sym_8015 R.aux_sym_849 R.aux_sym_5369 R.aux_sym_4354 R.aux_sym_10335 R.aux_sym_4995 R.aux_sym_3149 R.aux_sym_6763 R.aux_sym_8298) hK hS
    (R.aux_sym_3065 R.K1 hB hK (R.aux_sym_10471 hO) (R.aux_sym_6929 R.K1 R.aux_sym_10280 (R.E2 R.K1) (R.aux_sym_2639 R.K1))) (R.E6 R.K1 R.aux_sym_2105) (R.E7 R.K1 hK R.aux_sym_10825 R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.aux_sym_849 (R.aux_sym_10678 R.K1 R.aux_sym_849 R.aux_sym_2105))) (R.aux_sym_1183 (R.aux_sym_3199 R.aux_sym_918) (R.aux_sym_7320 R.aux_sym_918) (R.aux_sym_2948 R.aux_sym_918)) R.aux_sym_2105 hO
    (R.aux_sym_705 R.aux_sym_2105 R.A2) n d hd
  obtain ⟨c, hc⟩ := R.aux_sym_6446 R.M0 R.aux_sym_2105 R.aux_sym_1090 (R.aux_sym_7414 R.M0) (R.AuxNs2628 R.M0 R.aux_sym_2105 hL (R.aux_sym_9823 R.M0 R.aux_sym_1090 (R.M2 R.M0)) R.AuxNs693)
    (R.AuxNs6376 R.M0 R.aux_sym_2105 hL) n d r θ hθ
  have h4 := R.aux_sym_9301 R.aux_sym_2105 (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.aux_sym_7618 R.aux_sym_8648 (R.aux_sym_448 R.aux_sym_2105 hO R.aux_sym_8648 (R.aux_sym_5345 R.aux_sym_2105 R.aux_sym_8648) (R.aux_sym_7370 R.S0)) n d r c _ (by omega) hc h4⟩

theorem AuxNs5479.aux_sym_10445 (R : AuxNs5479) : AuxNs5459 :=
  have hO := R.aux_sym_8971 R.aux_sym_2105 R.A2
  have hF := R.aux_sym_5345 R.aux_sym_2105 R.aux_sym_8648
  have hP := R.aux_sym_8303 R.aux_sym_2105 hO R.aux_sym_8648 hF
  R.fld_2257 R.aux_sym_2105 R.aux_sym_8648 hP (R.AuxNs6806 R.aux_sym_2105 hO R.aux_sym_8648 hF hP (R.aux_sym_6087 R.aux_sym_2105 hO) R.aux_sym_41)

end aux_sym_4033.aux_sym_8701
