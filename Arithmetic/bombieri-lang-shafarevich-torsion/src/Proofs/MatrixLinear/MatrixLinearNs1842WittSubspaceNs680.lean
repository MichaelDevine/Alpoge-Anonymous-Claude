import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
import Proofs.CoreArithmetic.MatrixLinearNs1842CombinatoricsGraphNs978

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex NumberField
open MatrixLinearNs790 (complexAnalyticDef_42 artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 ComplexAnalyticNs154 IsSumMatrixExistsPred det_eq_lem_278 ConvexMeasureNs1108 Dual)

section
variable {κ : Type} [Fintype κ]
def WittSubspaceNs680 (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : AlgClosureLoc10) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def WittSubspaceNs1056 (v : κ → ℂ) : Prop := ∃ t, WittSubspaceNs680 v t
def absDef_560 (v : κ → ℂ) : ℝ := sInf {t | WittSubspaceNs680 v t}
end
def CardStruct : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, WittSubspaceNs680 v t → absDef_560 v = t ∧ 0 ≤ t) ∧
    (WittSubspaceNs1056 v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, absDef_560 (fun i => σ (v i)) = absDef_560 v) ∧
    ∀ (k : AlgClosureLoc10) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = IsMvpolyPolyCoeffNeZeroPred v i) →
      absDef_560 v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * absDef_560 v) ∧
  ∀ (K : AlgClosureLoc10) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * absDef_560 (fun j => (x i j : ℂ)) ≤ c

structure PolynomialRingsNs1906 {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  core_arithmetic_prop_of_sum_lem_62 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def ArtinGaloisNs3102 : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), PolynomialRingsNs1906 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def core_arithmetic_eq_lem_154 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  SchemesCurvesNs116 E (matrix_linear_exists_lem N fun i => ((a i : ℕ) : ℤ)) θ P
def MatrixLinearNs996 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ →
  (∀ P, ∃ c, SchemesCurvesNs116 E (det_eq_lem_278 c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', core_arithmetic_eq_lem_154 E θ M 0 a ≠ 0 → ‖core_arithmetic_eq_lem_154 E θ M 0 a'‖ ≤ b * ‖core_arithmetic_eq_lem_154 E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖SchemesCurvesNs116 E (det_eq_lem_278 c) θ P‖
def WittSubspaceWeightNs10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → g ≤ Fintype.card ι → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M P)) ∧ (∀ a, artinGaloisDef_98 a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N P) ∧
      absDef_560 (core_arithmetic_eq_lem_154 E θ N P) ≤ absDef_560 (core_arithmetic_eq_lem_154 E θ M P) + c * (absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |absDef_560 (core_arithmetic_eq_lem_154 E θ M (P + Q)) + absDef_560 (core_arithmetic_eq_lem_154 E θ M (P - Q)) - 2 * absDef_560 (core_arithmetic_eq_lem_154 E θ M P) - 2 * absDef_560 (core_arithmetic_eq_lem_154 E θ M Q)| ≤
        c * (absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) + 1)
def ArtinGaloisNs32 : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def MatrixLinearNs1366 : Prop := ∀ g (A : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ τ' ∈ MatrixLinearNs2372.absDef_314 g, MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 A) * MatrixLinearNs2372.artinGaloisDef_132 τ = MatrixLinearNs2372.artinGaloisDef_132 τ' * MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 A) →
  ∃ (s : ℂ) (n : (MatrixLinearNs2372.artinGaloisDef_1040 g → Fin (2 * D)) → ℤ) (x : (MatrixLinearNs2372.artinGaloisDef_1040 g → Fin (2 * D)) → MatrixLinearNs2372.artinGaloisDef_1040 g → ℤ), s ≠ 0 ∧ ∀ y,
    s * MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisLePred46 τ' ((D : ℝ)⁻¹ • MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 A) *ᵥ y) =
      ∑ m, complexAnalyticDef_42 (n m / (8 * D ^ 4)) * SchemesCurvesNs116 (-J (Fin g) ℤ) (matrix_linear_exists_lem (2 * D ^ 2) (x m)) (MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisLePred46 τ) y
def ArtinGaloisNs2224 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = MatrixLinearNs790.submoduleMatrixMatrixDef_2 φ *ᵥ x ∧ (f' x : ι → ℝ) = MatrixLinearNs790.submoduleMatrixMatrixDef_2 φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (MatrixLinearNs790.submoduleMatrixMatrixDef_2 φ)ᵀ * Q = Q * MatrixLinearNs790.submoduleMatrixMatrixDef_2 φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def IsSubmoduleIffPred60 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, WittSubspaceNs1056 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
  ∃ (𝒜 : Submodule ℚ (MatrixLinearNs2372.artinGaloisDef_1040 g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ WittSubspaceNs1056 (wittSubspaceDef_1026 M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : artinGaloisDef_98 a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ absDef_560 (wittSubspaceDef_1026 M τ x) + c * (absDef_560 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → WittSubspaceNs1056 (wittSubspaceDef_1026 N τ x) ∧ absDef_560 (wittSubspaceDef_1026 N τ x) ≤ B x x + c * (absDef_560 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) + 1)) ∧
      ∀ φ : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ, MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 φ) = MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 φ) * MatrixLinearNs2372.artinGaloisDef_132 τ → ∃ y : 𝒜,
        (y : MatrixLinearNs2372.artinGaloisDef_1040 g → ℝ) = MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def PolynomialRingsNs244 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  ComplexAnalyticNs154 E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ matrixNormSumDef E J w → 60 * R * matrixNormSumDef E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def BinaryPolynomial : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, absDef_560 (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def IsMatrixExistsPred38 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ (((j : ℝ) / N) • w)) =
    s * SchemesCurvesNs116 E (matrix_linear_exists_lem N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + artinGaloisDef_98 c))) ∧
  ∀ a b, σ (complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2)) = complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N (u *ᵥ a)) (matrix_linear_exists_lem N (u *ᵥ b)) / 2)
def MatrixLinearNs1854 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : AlgClosureLoc10) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), CoreArithmeticNs1748 E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * matrixNormSumDef E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, IsMatrixExistsPred38 E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N ((t : ℝ) • w)) ∧ absDef_560 (core_arithmetic_eq_lem_154 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖SchemesCurvesNs116 E (det_eq_lem_278 h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * SchemesCurvesNs116 E (y i) θ (((j : ℝ) / 2 ^ n) • w + artinGaloisDef_98 a) = 0
def CoreArithmeticNs1156 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, ComplexAnalyticNs154 E J (f i)) →
  IsLeast (ConvexMeasureNs1108 J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + artinGaloisDef_98 a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def MvpolyPolyStruct108 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def IsLogHeightFinrankExistsPred10 : Prop := ∃ c : ℕ, ∀ (k : AlgClosureLoc10) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def IsMatrixLinearEqPred1544 : Prop := MatrixLinearNs2372.IsConvexMeasureEqPred2 → MatrixLinearNs2372.IsArtinGaloisExistsPred504 → MatrixLinearNs2372.MatrixLinearNs1854.CoreArithmeticNs3954 → MatrixLinearNs2372.MatrixLinearNs1854.ArtinGaloisNs2546 → MatrixLinearNs2372.MatrixLinearNs1854.CoreArithmeticNs2394 → MatrixLinearNs790.CoreArithmeticNs3744 → MatrixLinearNs790.PolynomialRingsNs2338 → IsAbelianHeightsExistsPred28 → CardStruct → MatrixLinearNs996 → IsSubmoduleIffPred60 → MatrixLinearNs1854 → CoreArithmeticNs1156 → IsAbelianHeightsExistsPred2

end OptimalSubvarieties.MatrixLinearNs1842
