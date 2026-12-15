import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (complexAnalyticDef_42 artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 MatrixLinearNs2040 Std IsSumMatrixExistsPred det_eq_lem_278 IsRat matrixMatrixDef_106 submoduleMatrixMatrixDef_2 InjTypeclass ConvexMeasurePermNs)

def ArtinGaloisNs2550 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def val_iff_lem_8 {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def PolynomialRingsNs410 {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, ArtinGaloisNs2550 ν t → val_iff_lem_8 ν x ≤ t ^ e * val_iff_lem_8 ν y
def ArtinGaloisNs2632 {κ : Type} (k : AlgClosureLoc10) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def SchemesCurvesNs450 (k : AlgClosureLoc10) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def AbelianHeightsNs24 : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (PolynomialRingsNs410 y → PolynomialRingsNs410 x) ∧ (WittSubspaceNs1056 y → x ≠ 0 → WittSubspaceNs1056 x ∧ absDef_560 x ≤ absDef_560 y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), WittSubspaceNs1056 x → (∀ s : ℂ, s ≠ 0 → WittSubspaceNs1056 (s • x) ∧ absDef_560 (s • x) = absDef_560 x) ∧
    ∀ n : ℕ, WittSubspaceNs1056 (x ^ n) ∧ absDef_560 (x ^ n) = n * absDef_560 x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), WittSubspaceNs1056 x → WittSubspaceNs1056 y →
    WittSubspaceNs1056 (fun p : κ × κ' => x p.1 * y p.2) ∧ absDef_560 (fun p : κ × κ' => x p.1 * y p.2) = absDef_560 x + absDef_560 y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def PolynomialRingsNs300 (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + det_eq_lem_278 c) ≠ 0
def core_arithmetic_le_lem_22 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  SchemesCurvesNs116 E (matrix_linear_exists_lem N a.1) θ (v *ᵥ artinGaloisDef_98 a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def IsAbsExistsPred162 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → PolynomialRingsNs300 θ → 0 < H → 0 < n → core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, ArtinGaloisNs2550 ν t →
    let ψ := fun a => val_iff_lem_8 ν fun c : ι → Fin (4 * H) =>
      core_arithmetic_le_lem_22 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀
    PolynomialRingsNs1906 (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * val_iff_lem_8 ν ![1, 1 / 2] ^ g)
      (val_iff_lem_8 ν (IsMvpolyPolyCoeffNeZeroPred (core_arithmetic_eq_lem_154 E θ (4 * H) 0))) (fun a => ν (core_arithmetic_le_lem_22 E θ (4 * H * n) v S a / core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def MatrixStruct54 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → PolynomialRingsNs300 θ
def IsArtinGaloisEqPred136 : Prop := CardStruct → AbelianHeightsNs24 → ArtinGaloisNs3102 → IsAbsExistsPred162 → MatrixStruct54 → WittSubspaceWeightNs10

def CoreArithmeticNs1878 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, absDef_560 (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def IsValProdExistsPred : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : AlgClosureLoc10) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), CoreArithmeticNs1748 E J θ → 0 < N' → 1 ≤ η → 60 * R * matrixNormSumDef E J w ≤ 1 →
  (∀ σ, SchemesCurvesNs450 k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), IsMatrixExistsPred38 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N ((t : ℝ) • w)) ∧ absDef_560 (core_arithmetic_eq_lem_154 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖SchemesCurvesNs116 E (matrix_linear_exists_lem N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * SchemesCurvesNs116 E (matrix_linear_exists_lem N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + artinGaloisDef_98 (N' • a)) = 0
def CoreArithmeticNs3668 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, CoreArithmeticNs1748 E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → IsMatrixExistsPred38 E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    IsMatrixExistsPred38 E θ N σ u ((q : ℝ) • w + artinGaloisDef_98 l) (q • c + (u *ᵥ l - l))) ∧
  (PolynomialRingsNs300 θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * SchemesCurvesNs116 E (matrix_linear_exists_lem (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (MatrixLinearNs790.ConvexMeasureNs1108 J w) W
def IsMatrixMatrixExistsPred22 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : AlgClosureLoc10) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, SchemesCurvesNs450 k σ → ∀ N, 0 < N → ∀ n, ∃ u c, IsMatrixExistsPred38 E θ N σ u (v *ᵥ artinGaloisDef_98 n) c
def MatrixLinearNs100 {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def matrixMatrixDef_282 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : AlgClosureLoc10) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M 0) → absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) ≤ X →
  (∀ j, WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M (vᵀ j)) ∧ absDef_560 (core_arithmetic_eq_lem_154 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖core_arithmetic_eq_lem_154 E θ M P a‖) → IsMatrixMatrixExistsPred22 E θ k v → MatrixLinearNs100 v ((X + 2) ^ c)
def IsFinrankMatrixExistsPred4 : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : AlgClosureLoc10) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, MatrixLinearNs2372.ex (z j) ∈ k ∧ absDef_560 ![1, MatrixLinearNs2372.ex (z j)] ≤ X) → MatrixLinearNs100 (replicateRow Unit z) ((X + 2) ^ c)

def IsMvpolyPolyCardExistsPred10 (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def MatrixLinearNs62 {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * IsMvpolyPolyCardExistsPred10 κ E * A = ((D : ℤ) ^ 2) • IsMvpolyPolyCardExistsPred10 κ E ∧ matrixMatrixDef_106 A ∈ InjTypeclass (IsMvpolyPolyCardExistsPred10 κ J)
def SchemesCurvesNs38 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), MatrixLinearNs62 E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, SchemesCurvesNs116 E (matrix_linear_exists_lem M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, SchemesCurvesNs116 E (matrix_linear_exists_lem (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def IsMatrixMemPred2 : Prop := MatrixLinearNs1366 ∧ ∀ g, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, SchemesCurvesNs38 (-J (Fin g) ℤ) (-MatrixLinearNs2372.artinGaloisDef_132 τ) (MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisLePred46 τ)
def coreArithmeticDef_1294 {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def MatrixLinearNs1632 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), MatrixLinearNs2040 E J → Std E →
  0 ≤ X → ConvexMeasurePermNs (InjTypeclass J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, MatrixLinearNs62 E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ matrixMatrixDef_106 (coreArithmeticDef_1294 (A l)) ∈ InjTypeclass J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      InjTypeclass J ⊆ Submodule.span ℚ (Set.range fun l => matrixMatrixDef_106 (coreArithmeticDef_1294 (A l)))
def ArtinGaloisNs26 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : AlgClosureLoc10),
  CoreArithmeticNs1748 E J θ → PolynomialRingsNs300 θ → SchemesCurvesNs38 E J θ → MatrixLinearNs62 E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 (coreArithmeticDef_1294 A)) *ᵥ p
  (WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N p) → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N 0) → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M p') ∧
    absDef_560 (core_arithmetic_eq_lem_154 E θ M p') ≤ absDef_560 (core_arithmetic_eq_lem_154 E θ N p) + absDef_560 (core_arithmetic_eq_lem_154 E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (MatrixLinearNs2372.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → ArtinGaloisNs2632 k (core_arithmetic_eq_lem_154 E θ N p) → ArtinGaloisNs2632 k (core_arithmetic_eq_lem_154 E θ N 0) → ArtinGaloisNs2632 k (core_arithmetic_eq_lem_154 E θ M p'))
def IsFinrankExistsPred132 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : AlgClosureLoc10) [NumberField k]
  (w : ι → ℝ) (N : ℕ), CoreArithmeticNs1748 E J θ → 0 < N → (∀ σ, SchemesCurvesNs450 k σ → ∃ u b, IsMatrixExistsPred38 E θ N σ u w b) → ∃ k' : AlgClosureLoc10,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ArtinGaloisNs2632 k' (core_arithmetic_eq_lem_154 E θ N w)
def IsNormLePred34 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), MatrixLinearNs2040 E J → Std E →
  MatrixLinearNs1724 U X → (∀ w ∈ U, J * OptimalSubvarieties.submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * matrixMatrixDef_106 E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, MatrixLinearNs62 E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ submoduleMatrixSubmoduleDef ℝ U,
    (D : ℝ)⁻¹ • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def IsPrimeInjExistsPred : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    MatrixLinearNs1724 U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ submoduleMatrixSubmoduleDef K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end OptimalSubvarieties.MatrixLinearNs748
