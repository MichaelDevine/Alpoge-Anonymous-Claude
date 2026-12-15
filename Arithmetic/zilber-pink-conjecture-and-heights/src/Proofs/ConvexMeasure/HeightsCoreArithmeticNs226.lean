module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.ConvexMeasure.HeightsSchemesCurvesNs400Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

inductive CoreArithmeticNs226
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def CoreArithmeticNs226.u : CoreArithmeticNs226 → ℕ → ℕ | .fin u => u | .inf u => u
def CoreArithmeticNs226.sumDef_10 : CoreArithmeticNs226 → convexMeasureDef_58 | .fin u => IsAbelianHeightsLePred24 u | .inf _ => 1
def CoreArithmeticNs226.sum_eq_lem_32 : CoreArithmeticNs226 → convexMeasureDef_416 → convexMeasureDef_416 → convexMeasureDef_416
  | .fin u, X, Y => X + IsAbelianHeightsLePred24 u • Y
  | .inf u, X, Y => IsAbelianHeightsLePred24 u • X + Y
noncomputable def CoreArithmeticNs226.depth (R : ConvexMeasureNs2052) (𝔭 : CoreArithmeticNs226) : ℝ := R.matrix_linear_le_lem_4 fun i => Real.log (𝔭.u i)
def CoreArithmeticNs226.ConvexMeasureSitesNs2 (R : ConvexMeasureNs2052) (𝔭 : CoreArithmeticNs226) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def CoreArithmeticNs226.ArtinGaloisNs2326 (R : ConvexMeasureNs2052) : CoreArithmeticNs226 → CoreArithmeticNs226 → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def matrixMatrixDef_4 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def mass_2 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def core_arithmetic_eq_of_matrix_lem_476 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def IsConvexMeasureLePred8 {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, core_arithmetic_eq_of_matrix_lem_476 a' l ≤ core_arithmetic_eq_of_matrix_lem_476 a l ∧ core_arithmetic_eq_of_matrix_lem_476 a l ≤ core_arithmetic_eq_of_matrix_lem_476 a' l + 1 ∧ core_arithmetic_eq_of_matrix_lem_476 a (l + 1) ≤ core_arithmetic_eq_of_matrix_lem_476 a' l

structure ConvexMeasureNs1562 (R : ConvexMeasureNs2052) where
  X : Type
  [cone : ConvexMeasureNs1358 X]
  [act : MulAction ProjectiveVarieties X]
  convex_measure_eq_lem_3814 : ∀ (g : ProjectiveVarieties) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  prop_fld_2298 : ∀ (g : ProjectiveVarieties) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  convex_measure_eq_lem_3466 : ∀ (g : ProjectiveVarieties) (x y : X), tensorLiouvilleDef_126 (g • x) (g • y) = tensorLiouvilleDef_126 x y
  D : X → ℝ
  convex_measure_eq_zero_lem_348 : ∀ x, 0 ≤ D x
  convex_measure_eq_lem_1554 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  convex_measure_le_lem_400 : ∀ (g : ProjectiveVarieties) x, D (g • x) = D x
  convex_measure_eq_lem_3980 : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  prop_fld_444 : ∀ A x, clip A x ∈ bdd (2 * A)
  convex_measure_le_lem_470 : ∀ A x, D (clip A x) ≤ D x
  convex_measure_le_lem_1958 : ∀ A x, norm_integral_eq_of_measurable_lem (clip A x) ≤ norm_integral_eq_of_measurable_lem x
  tendsto_eq_lem_298 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  val_fld_4552 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → convexMeasureDef_416) → (σ × Fin R.n → ℝ≥0) → X
  convex_measure_eq_lem_1290 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416), (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) → R.ConvexMeasureNs588 Z →
    ∃ c : ConvexMeasureNs994 X (σ × Fin R.n) (matrixMatrixDef_4 σ R.n κ), c.comb = K Z
  convex_measure_eq_lem_2208 : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → convexMeasureDef_416) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) → R.ConvexMeasureNs588 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  convex_measure_eq_lem_6206 : ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) (g : ProjectiveVarieties) a, (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  convex_measure_eq_lem_920 : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_416) a, (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) → K Z a = K Z' a
  convex_measure_eq_lem_7280 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416) (α γ : σ) (β χ : convexMeasureDef_58) a, α ≠ γ →
    (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) → R.ConvexMeasureNs588 Z → R.ConvexMeasureNs88 β → R.ConvexMeasureNs88 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.ConvexMeasureNs40 (β • Z α + χ • Z γ) z) → (∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  convex_measure_le_lem_1230 : ∀ (Z : convexMeasureDef_416) z (a : Fin R.n → ℝ≥0), R.ConvexMeasureNs40 Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ mass_2 R.n κ a * R.matrix_linear_le_lem_4 z
  B : CoreArithmeticNs226 → Type
  [coreArithmeticDef_2210 : ∀ 𝔭, MetricSpace (B 𝔭)]
  [artinGaloisDef_92 : ∀ 𝔭, CoreArithmeticNs176 (B 𝔭)]
  [core_arithmetic_mem_lem_248 : ∀ 𝔭, MulAction ProjectiveVarieties (B 𝔭)]
  [abs_mem_lem_250 : ∀ 𝔭, IsIsometricSMul ProjectiveVarieties (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  convexMeasureDef_398 : ∀ 𝔭, X → B 𝔭 → ℝ
  prop_fld_1510 : ∀ 𝔭 (g : ProjectiveVarieties) x, 𝔭.ConvexMeasureSitesNs2 R → ν 𝔭 (g • x) = g • ν 𝔭 x
  prop_fld_1490 : ∀ 𝔭 x y, 𝔭.ConvexMeasureSitesNs2 R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  prop_fld_1890 : ∀ 𝔭 x, 𝔭.ConvexMeasureSitesNs2 R → dist (ν 𝔭 x) (ν 𝔭 0) = norm_integral_eq_of_measurable_lem x
  abs_le_lem_368 : ∀ 𝔭 x, 𝔭.ConvexMeasureSitesNs2 R → CoreArithmeticNs176.IsConvexMeasureLePred68 (convexMeasureDef_398 𝔭 x)
  core_arithmetic_eq_zero_lem_512 : ∀ 𝔭 x, 𝔭.ConvexMeasureSitesNs2 R → convexMeasureDef_398 𝔭 x (ν 𝔭 0) = 0
  convex_measure_eq_lem_1024 : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.ConvexMeasureSitesNs2 R → convexMeasureDef_398 𝔭 (t • x) p = t * convexMeasureDef_398 𝔭 x p
  prop_fld_1394 : ∀ 𝔭 (g : ProjectiveVarieties) x p, 𝔭.ConvexMeasureSitesNs2 R → convexMeasureDef_398 𝔭 (g • x) (g • p) = convexMeasureDef_398 𝔭 x p
  core_arithmetic_le_lem_1526 : ∀ 𝔭 x y p q, 𝔭.ConvexMeasureSitesNs2 R → (convexMeasureDef_398 𝔭 x p - convexMeasureDef_398 𝔭 y p) - (convexMeasureDef_398 𝔭 x q - convexMeasureDef_398 𝔭 y q) ≤ dist x y * dist p q
  core_arithmetic_le_lem_6208 : ∀ 𝔭 x z, 𝔭.ConvexMeasureSitesNs2 R → tensorLiouvilleDef_126 x z ≤ convexMeasureDef_398 𝔭 x (ν 𝔭 z)
  prop_fld_1284 : ∀ 𝔭 x p, 𝔭.ConvexMeasureSitesNs2 R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + norm_integral_eq_of_measurable_lem x ^ 2 - 2 * convexMeasureDef_398 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → CoreArithmeticNs226) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).ConvexMeasureSitesNs2 R) →
    Pairwise (fun a a' => (𝔭 a).ArtinGaloisNs2326 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * convexMeasureDef_398 _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * convexMeasureDef_398 _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * convexMeasureDef_398 _ (x ⊞ z) (p a)
  prod_le_of_prime_lem : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (CoreArithmeticNs226.fin fun i => ∏ P ∈ Ps i, P).ConvexMeasureSitesNs2 R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] ConvexMeasureNs1562.cone ConvexMeasureNs1562.act ConvexMeasureNs1562.coreArithmeticDef_2210 ConvexMeasureNs1562.artinGaloisDef_92 ConvexMeasureNs1562.core_arithmetic_mem_lem_248 ConvexMeasureNs1562.abs_mem_lem_250

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

def ζ (t : ℝ≥0) (Z : convexMeasureDef_416) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def matrix_linear_ne_zero_lem_38 : ℝ := R.n * W.κ
def diff_deriv_eq_lem (𝔭 : CoreArithmeticNs226) (z x : W.X) : ℝ := W.convexMeasureDef_398 𝔭 z (W.ν 𝔭 x) - tensorLiouvilleDef_126 x z
def CoreArithmeticNs130 (𝔭 : CoreArithmeticNs226) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.diff_deriv_eq_lem 𝔭 z x = 0
def ConvexMeasureStruct78 (𝔭 : CoreArithmeticNs226) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, z α ∈ 𝔖) → W.CoreArithmeticNs130 𝔭 (Set.range (W.K Z))
def CoreArithmeticNs24 (𝔭 : CoreArithmeticNs226) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416) z (α γ : σ) a, α ≠ γ → R.ConvexMeasureNs52 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.sumDef_10 • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def IsPrimePrimeEqPred (𝔭 : CoreArithmeticNs226) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.ConvexMeasureNs764 (z α)) ∧ ∀ α < r, W.CoreArithmeticNs24 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.sumDef_10 i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def CoreArithmeticNs3170 (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.ConvexMeasureStruct78 (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.CoreArithmeticNs130 (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.CoreArithmeticNs24 (.fin P) 𝔖 w w'

structure ConvexMeasureNs where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (CoreArithmeticNs226.fin (u a)).ConvexMeasureSitesNs2 R
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun a a' => (CoreArithmeticNs226.fin (u a)).ArtinGaloisNs2326 R (.fin (u a'))
  polynomial_rings_prop_of_prime_lem_38 : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  prop_fld_466 : ∀ a, (CoreArithmeticNs226.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def ConvexMeasureNs.wittSubspaceDef_534 {W : ConvexMeasureNs1562 R} (τ : W.ConvexMeasureNs) (x : W.X) : ℝ :=
  ∑ a, (CoreArithmeticNs226.fin (τ.u a)).depth R * W.convexMeasureDef_398 _ x (τ.pt a)
noncomputable def ConvexMeasureNs.bound {W : ConvexMeasureNs1562 R} (τ : W.ConvexMeasureNs) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end ConvexMeasureNs1562

structure ConvexMeasureNs908 (R : ConvexMeasureNs2052) (a b c : ℕ → ℕ) extends ConvexMeasureNs1562 R where
  convex_measure_le_of_log_lem_6 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416) z (α γ : σ) w (𝔭 : CoreArithmeticNs226), α ≠ γ →
    R.ConvexMeasureNs52 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.ConvexMeasureSitesNs2 R →
    IsConvexMeasureLePred8 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (norm_integral_eq_of_measurable_lem (K Z w) ^ 2 - (mass_2 R.n κ (fun j => w (α, j)) - mass_2 R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toConvexMeasureNs1562.convexMeasureDef_398 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toConvexMeasureNs1562.CoreArithmeticNs3170 𝔖 P
  prop_fld_814 : ∀ (τ : toConvexMeasureNs1562.ConvexMeasureNs) x, -D x + τ.wittSubspaceDef_534 x ≤ τ.bound * norm_integral_eq_of_measurable_lem x
  S : X → X → X → ℝ
  convex_measure_le_lem_1004 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  convexMeasureDef_136 : (ℕ → ℕ) → X → X → ℝ
  logDef_82 : X → X → ℝ
  witt_subspace_eq_lem_526 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R →
    (CoreArithmeticNs226.fin v').depth R = 0 → R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    convexMeasureDef_136 v y z = (CoreArithmeticNs226.fin u).depth R * toConvexMeasureNs1562.convexMeasureDef_398 _ y (ν (.fin u) ((r : ℝ≥0) • z))
  witt_subspace_eq_zero_lem_106 : ∀ v y z, (CoreArithmeticNs226.fin v).depth R = 0 → R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v) → convexMeasureDef_136 v y z = 0
  witt_subspace_eq_of_log_lem : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R →
    R.matrix_linear_le_lem_4 (fun i => Real.log (c i / a i)) = ξ * (CoreArithmeticNs226.inf u).depth R →
    logDef_82 y z = (CoreArithmeticNs226.inf u).depth R * toConvexMeasureNs1562.convexMeasureDef_398 _ y (ν (.inf u) (ξ • z))
  witt_subspace_le_lem_216 : ∀ v y z y' z', R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v) → convexMeasureDef_136 v y z - convexMeasureDef_136 v y' z' ≤
    (CoreArithmeticNs226.fin v).depth R * (dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z')
  UniformBounds : ∀ (τ : toConvexMeasureNs1562.ConvexMeasureNs) (A₀ A₁ : ℝ≥0) (z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → core_arithmetic_eq_of_matrix_lem_184 ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.wittSubspaceDef_534 y + convexMeasureDef_136 a y z₀ + convexMeasureDef_136 b y z₁ + convexMeasureDef_136 c y core_arithmetic_eq_of_matrix_lem_184 + logDef_82 y z₀ ≤
      (CoreArithmeticNs226.fin c).depth R * (norm_integral_eq_of_measurable_lem y * (S z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 + norm_integral_eq_of_measurable_lem y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.wittSubspaceDef_534 z₀) + (D z₁ - τ.wittSubspaceDef_534 z₁) + (D core_arithmetic_eq_of_matrix_lem_184 - τ.wittSubspaceDef_534 core_arithmetic_eq_of_matrix_lem_184)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  log_eventually_lem_18 : ∀ (Z : Fin 2 → convexMeasureDef_416) z, R.ConvexMeasureNs52 Z z → (∀ α, 0 < R.matrix_linear_le_lem_4 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toConvexMeasureNs1562.ζ 1 (Z 0)) (toConvexMeasureNs1562.ζ 1 (Z 0 + Z 1)) (toConvexMeasureNs1562.ζ 1 (Z 1)) ^ 2))

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

structure SchemesCurvesNs262 (R : ConvexMeasureNs2052) where
  σ : Type
  [val_fld_2306 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [val_fld_4212 : DecidableEq ι]
  core_arithmetic_eq_lem_17920 : σ → ι
  Z : σ → convexMeasureDef_416
  z : σ → ℕ → ℝ
  t : ι → ℝ
  convex_measure_le_lem_750 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => core_arithmetic_eq_lem_17920 α = k).card ≤ 2
  val_fld_160 : ∀ k, R.ConvexMeasureNs52 (fun α : {α // core_arithmetic_eq_lem_17920 α = k} => Z α) fun α => z α
  artin_galois_lt_lem_786 : ∀ α, 0 < R.matrix_linear_le_lem_4 (z α)
  deriv_norm_eventually_lem : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 (Q k)) ∧ (CoreArithmeticNs226.fin (Q k)).depth R < t k) →
    R.IsConvexMeasureEqPred190 Z fun α => Q (core_arithmetic_eq_lem_17920 α)
attribute [instance] SchemesCurvesNs262.val_fld_2306 SchemesCurvesNs262.fι SchemesCurvesNs262.val_fld_4212
noncomputable def MatrixLinearNs596 (d : SchemesCurvesNs262 R) (x : W.X) : ℝ :=
  ∑ k, d.t k * tensorLiouvilleDef_126 x (W.K (fun α : {α // d.core_arithmetic_eq_lem_17920 α = k} => d.Z α) fun p => top R.n 1 p.2)

end ConvexMeasureNs908

noncomputable def expDef_4 (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def convexMeasureDef_468 (n r : ℕ) : ℝ := 3 * √(8 * expDef_4 n r + 4 * expDef_4 n r ^ 2)

end PlacedTensorLiouville.Heights
