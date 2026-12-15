module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CombinatoricsGraphNs232

theorem ArtinGaloisNs1530.mono (w : CombinatoricsGraphNs232 L) {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : w.ArtinGaloisNs1530 c' sc g) :
    w.ArtinGaloisNs1530 c sc g := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  exact ⟨AnalyticZeroFree.ConvexMeasureNs326.mono hcc h.1, ArtinGaloisNs2642.convex_measure_prop_lem_1146 w h.2 val_fld_5822 hcc⟩

theorem ArtinGaloisNs1530.core_arithmetic_prop_lem_970 (w : CombinatoricsGraphNs232 L) {c : ℕ} {sc sc₁ : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : w.ArtinGaloisNs1530 c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.ArtinGaloisNs1530 c sc₁ g := by
  unfold CombinatoricsGraphNs232.ArtinGaloisNs1530 CombinatoricsGraphNs232.ArtinGaloisNs2642 ConvexMeasureNs326 ArtinGaloisNs1314 at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (h : a = b) : ∃ J' : w.ConvexMeasureNs1206 sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end CombinatoricsGraphNs232

theorem CoreArithmeticNs3442.tensor_liouville_le_lem_6 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.CoreArithmeticNs3442 J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 (∀ α, convexMeasureDef_696 w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.sum_le_lem_770 _ hy.fin) hy.ht

theorem CoreArithmeticNs3442.core_arithmetic_prop_lem_3948 (w : CombinatoricsGraphNs232 L) {sc sc' : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)}
    {J' : ∀ α, w.ConvexMeasureNs1206 sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.CoreArithmeticNs3442 J R D ε) :
    w.CoreArithmeticNs3442 J' R D ε := by
  intro X hX
  have e : w.IsZmodEqPred2 J' X = w.IsZmodEqPred2 J X := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, h]
  rw [e]
  exact hP X hX

end AnalyticZeroFree.Field.Quantitative
