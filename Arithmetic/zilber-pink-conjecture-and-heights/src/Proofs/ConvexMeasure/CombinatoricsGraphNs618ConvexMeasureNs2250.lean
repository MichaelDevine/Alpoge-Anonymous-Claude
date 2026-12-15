module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart53
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

def ConvexMeasureNs2250 (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : towerBound → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂] ∧
    L' = matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, zmodZmodDef_58 p 0 (L ω) = u * zmodZmodDef_58 p 0 (absZmodDef_14 E₁ E₂ v ω)

omit [W.IsDense] in
theorem convex_measure_eq_lem_4094 (h : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i μ = b i μ) : primeZmodDef_20 S n a = primeZmodDef_20 S n b := by
  have hc : ∀ m, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - a (m + 1)) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  funext E
  simp only [primeZmodDef_20, hc]

theorem convex_measure_eq_of_zmod_lem_466 (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') :
    zmodDef_164 S n b e E₁ E₂ v = primeZmodDef_20 S n b L ⊞₂ primeZmodDef_20 S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : towerBound → ZMod (p ^ 0)), primeZmodDef_20 S 0 c F = 0 := by
      intro c F
      simp [primeZmodDef_20, core_arithmetic_prop_lem_1546]
    simp only [zmodDef_164, convexMeasureDef_462, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', diff_det_eq_of_matrix_lem_6⟩ := zmod_eq_of_matrix_det_lem g hg E₁ E₂ v
  set X := absZmodDef_14 E₁ E₂ v with h_step_hyp_53260
  set Y := absZmodDef_26 E₁ E₂ v with h_step_hyp_54166
  have hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) := (matrix_linear_prop_of_zmod_lem_22 hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := matrix_linear_exists_of_zmod_lem_4 hXY 1 0
  obtain ⟨h_step_hyp_41136, h_ne_zero_hyp_1736⟩ := matrix_linear_exists_of_zmod_lem_4 hXY 0 1
  have hα : IsUnit α := by
    apply prime_eq_of_zmod_lem
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, bij_zmod_eq_lem_6 (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply zmod_eq_lem_238
    have h := hu h_step_hyp_41136
    rw [hL h_step_hyp_41136, h_ne_zero_hyp_1736.1, h_ne_zero_hyp_1736.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, bij_zmod_eq_lem_6 (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have h_zmod_eq_hyp_16 : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := zmod_eq_lem_432 S hb he 1 h1 hα.unit k hXY
  have h_zmod_eq_hyp_8 : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [h_zmod_eq_hyp_8] at s1
  have h_le_hyp_12244 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂])) := by
    refine MatrixLinearNs1134.convex_measure_eq_lem_3554 hXY fun ω ω' => ?_
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, h_zmod_eq_hyp_16] using h3
  have h_le_hyp_8266 : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul diff_det_eq_of_matrix_lem_6
  have h0 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := zmod_eq_lem_432 S he hb 0 h0 h_le_hyp_8266.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) h_le_hyp_12244
  have h_zmod_eq_hyp_32 : (fun ω => (h_le_hyp_8266.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂] ω) = matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * h_zmod_eq_hyp_16
  rw [h_zmod_eq_hyp_32] at s2
  show primeZmodDef_20 S n b X ⊞₂ primeZmodDef_20 S n e Y = _
  rw [← s1, convex_measure_eq_lem_5090, ← s2, convex_measure_eq_lem_5090]

end AnalyticZeroFree.Cone
