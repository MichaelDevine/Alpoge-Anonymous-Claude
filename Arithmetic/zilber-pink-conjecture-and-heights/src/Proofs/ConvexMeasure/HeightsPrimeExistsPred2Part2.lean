module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart53
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart31

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
export _root_.PlacedTensorLiouville.Heights (SchemesCurvesNs400 matrixMatrixDef_4 core_arithmetic_eq_of_matrix_lem_476 mass_2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

section IsMatrixLinearEventuallyPred16
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}
open Classical in
def IsPrimeExistsPred2 [Infinite K] (hM : M.mass_2 = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : ConvexMeasureNs2026.Data2 M k, (∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (N v)) ∧ D.z = z then (h.choose.h hM).convex_measure_eq_lem_120 s else 0
open Classical in
def primeDef_4 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  MatrixLinearNs370.convexMeasureDef_844 p (Finset.univ.image N) (Function.extend N z 0) s
def MatrixLinearNs1366 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def matrixMatrixDef_14 (ρ : ℕ) (x : M.F) : M.F := (x.convex_measure_prop_lem 1 0 one_pos).convex_measure_le_lem_8 ρ
def convexMeasureDef_462 (W : ConvexMeasureNs210 K) (l : ℝ≥0) {Γ : Type} (Z : towerBound → Γ) : W.M.F := l • W.F (ConvexMeasureNs406.F (Setoid.ker Z))
end IsMatrixLinearEventuallyPred16

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def zmodZmodDef_250 (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def zmodZmodDef_120 {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def SchemesCurvesNs758 (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → towerBound → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure ZmodZmodStruct {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} (ζ : SchemesCurvesNs758 W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a b,
    MatrixLinearNs1134 (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (t : ℝ≥0) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a b, MatrixLinearNs1134 (fun ω α => E α ω) →
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → towerBound → ZMod (p ^ n)) (i : τ ↪ σ) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  zmod_eq_lem_226 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (g : SchemesCurvesNs400),
    MatrixLinearNs1134 (fun ω α => E α ω) → g • ζ E a = ζ (fun α => convex_measure_eq_lem_1760 g (E α)) a
  wittSubspaceDef_454 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → MatrixLinearNs1134 (fun ω α => E α ω) → (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  zmod_fld_2 : ∀ {Δ : Type} (E : towerBound → ZMod (p ^ n)) (Z : towerBound → Δ) (f : Δ → ZMod (p ^ n)) a, MatrixLinearNs1134 E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ convexMeasureDef_462 W l Z = ζ (fun _ : Unit => E) a ⊞₂ convexMeasureDef_462 W l Z
  mod : ∀ (E E' : towerBound → ZMod (p ^ n)) a, MatrixLinearNs1134 E → MatrixLinearNs1134 E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(MatrixLinearNs370.H fun ω => E ω - E' ω)
  zmod_fld : ∀ {Δ : Type} (E : towerBound → ZMod (p ^ n)) (Z : towerBound → Δ) a, MatrixLinearNs1134 E → Indep E Z →
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ (fun _ : Unit => E) a) (convexMeasureDef_462 W 1 fun ω => (E ω, Z ω)) = mass_2 n κ₁ fun j => a ((), j)
  matrix_linear_mem_lem_128 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → MatrixLinearNs370.IsConvexMeasureMemPred12 W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (Z : towerBound → Δ) a b
    (y y' : W.M.F), MatrixLinearNs1134 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → MatrixLinearNs370.IsConvexMeasureEqPred234 W Z y → MatrixLinearNs370.IsConvexMeasureEqPred234 W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → (ζ E a).integrable_integral_eq_of_tendsto_lem = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (A : ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).convex_measure_le_lem_8 A)) ^ 2 ≤ 3 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 4

def IsPolynomialRingsEqPred228 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} (ζ : SchemesCurvesNs758 W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → towerBound → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    MatrixLinearNs1134 (fun ω α => E α ω) → Function.Injective (fun v => zmodZmodDef_120 (N v)) → IsUnit β → s * zmodZmodDef_120 β = zmodZmodDef_120 χ →
    k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 - (mass_2 n κ (fun j => a (α, j)) - mass_2 n κ fun j => a (γ, j)) - e ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (zmodZmodDef_250 s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def absDef_114 {W : MatrixLinearNs370.primeZmodDef_40 p} {n η Λ} (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) : SchemesCurvesNs758 W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (MatrixLinearNs370.lo η q.2.1).toNNReal

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
