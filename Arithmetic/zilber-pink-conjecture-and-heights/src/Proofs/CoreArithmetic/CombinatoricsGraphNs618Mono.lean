module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem ConvexMeasureNs326.mono {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs326 c' sc g) : ConvexMeasureNs326 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, hlo, h_step_hyp_14172, hY⟩ := h
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
    nlinarith
  have h_exists_hyp_204 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_le_hyp_5008 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos deriv_coeff_nat_deg_le_lem_6), hτ⟩, hK, h_le_hyp_7728, le_trans deriv_coeff_nat_deg_le_lem_6 h_step_hyp_55652, le_trans h_exists_hyp_204 h_le_hyp_10894,
    le_trans h_exists_hyp_204 h_mem_hyp_2684, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos deriv_coeff_nat_deg_le_lem_6
  nlinarith

theorem ConvexMeasureNs326.core_arithmetic_prop_lem_970 {c : ℕ} {sc sc₁ : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs326 c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    ConvexMeasureNs326 c sc₁ g := by
  unfold ConvexMeasureNs326 ArtinGaloisNs1314 at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem CoreArithmeticNs3442.tensor_liouville_le_lem_6 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)} {R D ε : ℝ}
    (h : w.CoreArithmeticNs3442 J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d hy.fin) hy.ht

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    (h : a = b) : ∃ J' : w.ConvexMeasureNs1206 sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem CoreArithmeticNs3442.core_arithmetic_prop_lem_3948 (w : CombinatoricsGraphNs232) {sc sc' : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)}
    {J' : ∀ α, w.ConvexMeasureNs1206 sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.CoreArithmeticNs3442 J R D ε) :
    w.CoreArithmeticNs3442 J' R D ε := by
  intro X hX
  have e : w.IsZmodEqPred2 J' X = w.IsZmodEqPred2 J X := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, h]
  rw [e]
  exact hP X hX

end AnalyticZeroFree
