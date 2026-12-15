module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNePart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsConvexMeasureMemPred12 convexMeasureDef_844)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666

section ConvexMeasureNs280

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p)

def IsConvexMeasureEqPred234 {Γ : Type} (Z : towerBound → Γ) (y : W.M.F) : Prop := IsConvexMeasureMemPred12 W y ∧ ConvexMeasureConeNs2 Z y

structure ConvexMeasureNs280 (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → towerBound → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  combinatorics_graph_eq_lem_6112 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a b,
    MatrixLinearNs1134 (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  convex_measure_eq_of_zmod_lem_578 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (t : ℝ≥0)
    a, MatrixLinearNs1134 (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a b,
    MatrixLinearNs1134 (fun ω α => E α ω) →
    tensorLiouvilleDef_126 (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → towerBound → ZMod (p ^ n))
    (i : τ ↪ σ) a, MatrixLinearNs1134 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  zmod_eq_lem_226 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (g : convexMeasureDef_312),
    MatrixLinearNs1134 (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  matrix_linear_prop_of_submodule_lem_4 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → towerBound → ZMod (p ^ n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → MatrixLinearNs1134 (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  wittSubspaceDef_454 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → MatrixLinearNs1134 (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  zmod_fld_2 : ∀ {Δ : Type} (E : towerBound → ZMod (p ^ n)) (Z : towerBound → Δ) (κ : Δ → ZMod (p ^ n)) a
    (ϱ : ℝ≥0), MatrixLinearNs1134 E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z =
      comb (fun _ : Unit => E) a ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z
  mass : ∀ (E : towerBound → ZMod (p ^ n)) a, MatrixLinearNs1134 E →
    tensorLiouvilleDef_126 (comb (fun _ : Unit => E) a) (IsMvpolyPolyIdealEqZeroPred12 W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * absDef_16 η
  zmod_fld_4 : ∀ {Δ : Type} (E : towerBound → ZMod (p ^ n)) (Z : towerBound → Δ) a, MatrixLinearNs1134 E → Indep E Z →
    tensorLiouvilleDef_126 (comb (fun _ : Unit => E) a) (IsMvpolyPolyIdealEqZeroPred12 W fun ω => (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * absDef_16 η
  matrix_linear_mem_lem_128 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → IsConvexMeasureMemPred12 W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (Z : towerBound → Δ)
    a b (y y' : W.M.F), MatrixLinearNs1134 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z →
    IsConvexMeasureEqPred234 W Z y → IsConvexMeasureEqPred234 W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : towerBound → ZMod (p ^ n)) (Z : towerBound → Δ) a (y : W.M.F), MatrixLinearNs1134 E → Loc Z →
    IsConvexMeasureEqPred234 W Z y → 0 ≤ tensorLiouvilleDef_126 (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (k : ℕ),
    MatrixLinearNs1134 (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).schemes_curves_eq_lem_2 ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).schemes_curves_eq_lem_2 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm_integral_eq_of_measurable_lem (comb E a) ^ (2 * k)
  coprime_prod_exists_lem : ∀ (E E' : towerBound → ZMod (p ^ n)) a (ϱ : ℝ≥0), MatrixLinearNs1134 E → MatrixLinearNs1134 E' →
    (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤
      4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) → (comb E a).integrable_integral_eq_of_tendsto_lem = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), MatrixLinearNs1134 (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}

open Classical in
def ConvexMeasureNs280.MatrixLinearNs1182 {n η Λ} (𝒥 : ConvexMeasureNs280 W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : towerBound → ZMod (p ^ n))
    (s : OnePoint (ZMod p)) : W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0

open Classical in
def ConvexMeasureNs280.IsCardZmodLePred {n η Λ} (𝒥 : ConvexMeasureNs280 W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : towerBound → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (ZMod p)), MatrixLinearNs1134 (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := convexMeasureDef_844 p (N.map (linear_recurrence_le_lem p))
      (fun v => (lo η l).toNNReal • 𝒥.MatrixLinearNs1182 l j E₁ E₂ (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s)
    norm_integral_eq_of_measurable_lem h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * absDef_16 η -
            2 * N.card * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) + (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.MatrixLinearNs1182 l j E₁ E₂ s) ^ 2 =
      polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2

end ConvexMeasureNs280

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
