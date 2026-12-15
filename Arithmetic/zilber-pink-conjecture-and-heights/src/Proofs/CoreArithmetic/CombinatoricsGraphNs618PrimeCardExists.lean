module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

def IsPrimeCardExistsPred6 : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, ConvexMeasureNs1910 sc.n (a α)) → (∀ α, g.CoreArithmeticNs2604 (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (MatrixLinearNs298 lo hi : ℝ), g.β ≤ MatrixLinearNs298 → MatrixLinearNs298 ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        MatrixLinearNs298 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734),
      (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp sc.T →
      MatrixLinearNs1134 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgebraicNumbers β)] (U : ∀ β, towerBound → ZMod (AlgebraicNumbers β)),
      (∀ β, MatrixLinearNs1134 (U β)) → (∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀) → (∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbers β ∧ (AlgebraicNumbers β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω β => E β ω) ∧
        ∀ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) ω) ≤ sc.τ / 4) →
      (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : towerBound → ℤ), Loc V₀ → Loc V₀' →
      card_abs_prod_le_lem (fun ω => V₀ ω ≠ core_arithmetic_iff_lem_206 X ω + u * core_arithmetic_iff_lem_206 (U (.inr j)) ω) ≤ sc.τ / 4 →
      card_abs_prod_le_lem (fun ω => V₀' ω ≠ core_arithmetic_iff_lem_206 X ω + u' * core_arithmetic_iff_lem_206 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.ArtinGaloisNs2986 sc a (fun α => α.elim V₀ fun β => core_arithmetic_iff_lem_206 (U β)) x →
      w.ArtinGaloisNs2986 sc a (fun α => α.elim V₀' fun β => core_arithmetic_iff_lem_206 (U β)) x' →
      dist ((w.A.pl q₀).nu_2 (MatrixLinearNs298.toNNReal • x)) ((w.A.pl q₀).nu_2 (MatrixLinearNs298.toNNReal • x')) ≤ g.β / sc.T

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ]

def SchemesCurvesNs116 (ω : ConvexMeasureNs10) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → ℤ) (x : w.A.M.F) : Prop :=
  ω.ConvexMeasureNs2124 ε fun P => ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun ω α => E α ω) →
    (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (V α) ω) ≤ τ) → dist (w.A.primeDef_126 P x) (w.ideal_mem_of_mvpoly_poly_lem P n a E) ≤ e

end CombinatoricsGraphNs232

def zmodZmodDef_24 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → towerBound → ZMod m) (i j : σ) (s : ZMod m) :
    σ → towerBound → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def sumPrimeSpectrumDef_2 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.matrixMatrixDef_4 p n (b α) (b α)

def sumPrimeDef_6 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.mass_2 p n (b α)

def sumIntegralDef_4 (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ)

def sumDef_546 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, sumIntegralDef n (b α) (b α)

def sumDef_352 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, IsPrimeSumIntegralNeZeroPred n (b α)

def sumIntegralDef_2 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end AnalyticZeroFree
