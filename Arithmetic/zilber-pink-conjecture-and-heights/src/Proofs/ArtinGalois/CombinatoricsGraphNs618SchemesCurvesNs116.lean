module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CoreArithmetic.FieldCoreArithmetic198

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232 L)

def SchemesCurvesNs116 {ν : Type} [Fintype ν] (ω : ConvexMeasureNs10) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → towerBound → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.ConvexMeasureNs2124 ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n), w.IsPrimeZmodPropPred2 P n τ E V →
    dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n a E) ≤ e

end CombinatoricsGraphNs232

structure ArtinGaloisNs2146 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
    (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  convex_measure_eq_lem_2594 : ∀ i, ConvexMeasureNs1910 sc.n (a i)
  prop_fld_2110 : ∀ i, g.CoreArithmeticNs2604 (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  MatrixLinearNs298 : ℝ
  prop_fld_398 : g.β ≤ MatrixLinearNs298
  prop_fld_672 : MatrixLinearNs298 ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  abelian_heights_eq_lem_3072 : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    MatrixLinearNs298 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : towerBound → convexMeasureDef_696 w.D N
  T₀ : towerBound → h_step_hyp_47426
  T₁ : towerBound → h_step_hyp_44734
  val_fld_4334 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp sc.T
  card_le_fld_22 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp sc.T
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)
  prop_fld_380 : ∀ γ, MatrixLinearNs1134 (U γ)
  prop_fld_1116 : ∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀
  prop_fld_922 : ∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁
  prop_fld_1736 : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbers γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbers γ) ≤ sc.T
  h_mem_hyp_1340 : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
    w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (U γ))
  val_fld_5894 : (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace ArtinGaloisNs2146
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
  (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)

def V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L := fun α => α.elim (w.artinGaloisDef_1058 1 MatrixLinearNs2022.X) fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => MatrixLinearNs2022.MatrixLinearNs298.toNNReal * MatrixLinearNs2022.a i m μ

def ConvexMeasureNs1968 (lo hi : ℝ) : Prop :=
  ∀ m μ, (MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end ArtinGaloisNs2146

def IsPrimeCardExistsPred6 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)
      (p : CoreArithmeticNs226 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      MatrixLinearNs2022.ConvexMeasureNs1968 lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (MatrixLinearNs2022.τ • u) = 0 → p.1.ι (MatrixLinearNs2022.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : towerBound → 𝓞 L), Loc V₀ → Loc V₀' →
      card_abs_prod_le_lem (fun o => V₀ o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ sc.τ / 4 →
      card_abs_prod_le_lem (fun o => V₀' o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + u' * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) x →
      w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim V₀' fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) x' →
      dist ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x)) ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x')) ≤ g.β / sc.T

end AnalyticZeroFree.Field.Quantitative
