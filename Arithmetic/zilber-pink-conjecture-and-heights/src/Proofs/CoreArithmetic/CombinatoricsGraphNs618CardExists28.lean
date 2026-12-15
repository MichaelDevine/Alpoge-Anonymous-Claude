module
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618FourCycleEndpoints

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs3528
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem card_exists_lem_28 {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : towerBound → (Fin (G.n + 1) → convexMeasureDef_696 D m), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ zmodDef_370 b m (G.IsCoreArithmeticLtPred26 k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.core_arithmetic_lt_lem_826
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (Fin (G.n + 1) → convexMeasureDef_696 D m) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
    refine ⟨E, hE, ?_⟩
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 fun ω ⟨j, _, coeff_ne_zero_of_val_lem⟩ => coeff_ne_zero_of_val_lem (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases h_abs_le_hyp_60 : m ≤ G.B₀
  · obtain ⟨F, hF, h_eq_hyp_8116⟩ := CoreArithmeticNs512.card_ne_lem_28 G G.Z (CoreArithmeticNs512.core_arithmetic_eq_lem_21258 G) m h_abs_le_hyp_60 h_abs_le_hyp_60
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < k, G.IsCoreArithmeticLtPred26 k j = CoreArithmeticNs512.coreArithmeticDef_646 G G.Z j := fun j hj => by
      unfold IsCoreArithmeticLtPred26 CoreArithmeticNs512.coreArithmeticDef_646
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.IsCoreArithmeticLtPred26 k G.n = CoreArithmeticNs512.coreArithmeticDef_646 G G.Z G.n := fun matrix_linear_eq_lem_14132 => by
      unfold IsCoreArithmeticLtPred26 CoreArithmeticNs512.coreArithmeticDef_646
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [matrix_linear_mem_of_mvpoly_poly_lem_134, absDef_414]
    have hchain : ∀ j, k < j → j < G.n →
        card_abs_prod_le_lem (fun ω => G.IsCoreArithmeticLtPred26 k j ω ≠ CoreArithmeticNs512.coreArithmeticDef_646 G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.IsCoreArithmeticLtPred26 k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.IsCoreArithmeticLtPred26 k j = G.matrix_linear_mem_of_mvpoly_poly_lem_134 j := by unfold IsCoreArithmeticLtPred26; rw [ite_eq_right (by omega)]
      have e2 : G.IsCoreArithmeticLtPred26 k (j + 1) = G.matrix_linear_mem_of_mvpoly_poly_lem_134 (j + 1) := by unfold IsCoreArithmeticLtPred26; rw [ite_eq_right (by omega)]
      have matrix_linear_eq_lem_9940 : CoreArithmeticNs512.coreArithmeticDef_646 G G.Z j = fun ω => core_arithmetic_iff_lem_206 b (G.X j ω) := by
        unfold CoreArithmeticNs512.coreArithmeticDef_646; rw [ite_eq_left hjn]
      rw [e1, e2, matrix_linear_eq_lem_9940]
      exact G.card_ne_lem_30 hjn
    obtain ⟨E, hE, h_le_hyp_11748⟩ := CoreArithmeticNs2578.core_arithmetic_exists_lem_354 b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (CoreArithmeticNs512.coreArithmeticDef_646 G G.Z) (G.IsCoreArithmeticLtPred26 k) hF _ h_eq_hyp_8116 (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152 htop hchain
    refine ⟨E, hE, le_trans h_le_hyp_11748 ?_⟩
    rw [CoreArithmeticNs512.core_arithmetic_lt_of_sum_lem_4]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (Fin (G.n + 1) → convexMeasureDef_696 D m) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
    refine ⟨E, hE, le_trans (ConvexMeasureNs72.convex_measure_le_lem_142 _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp h_abs_le_hyp_60).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem card_exists_lem_40 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : towerBound → (Fin (G.n + 1) → convexMeasureDef_696 D m), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ zmodDef_370 b m (G.IsCoreArithmeticLtPred8 c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.PolynomialRingsNs134 + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.core_arithmetic_lt_lem_826
  have hQ : (0 : ℝ) < G.PolynomialRingsNs134 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.PolynomialRingsNs134)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (Fin (G.n + 1) → convexMeasureDef_696 D m) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
    refine ⟨E, hE, ?_⟩
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 fun ω ⟨j, _, coeff_ne_zero_of_val_lem⟩ => coeff_ne_zero_of_val_lem (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.PolynomialRingsNs134
  · obtain ⟨F, hF, h_eq_hyp_8116⟩ :=
      CoreArithmeticNs512.card_ne_lem_28 G G.R (CoreArithmeticNs512.core_arithmetic_le_lem_3954 G) m hm.1 hm.2
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < k, G.IsCoreArithmeticLtPred8 c₀ k j = CoreArithmeticNs512.coreArithmeticDef_646 G G.R j := fun j hj => by
      unfold IsCoreArithmeticLtPred8 CoreArithmeticNs512.coreArithmeticDef_646
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.IsCoreArithmeticLtPred8 c₀ k G.n = CoreArithmeticNs512.coreArithmeticDef_646 G G.R G.n := fun matrix_linear_eq_lem_14132 => by
      unfold IsCoreArithmeticLtPred8 CoreArithmeticNs512.coreArithmeticDef_646
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        card_abs_prod_le_lem (fun ω => G.IsCoreArithmeticLtPred8 c₀ k j ω ≠ CoreArithmeticNs512.coreArithmeticDef_646 G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.IsCoreArithmeticLtPred8 c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.IsCoreArithmeticLtPred8 c₀ k j = G.small (G.coreArithmeticDef_1846 c₀) j := by
        unfold IsCoreArithmeticLtPred8; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have matrix_linear_eq_lem_9940 : ∀ ω, CoreArithmeticNs512.coreArithmeticDef_646 G G.R j ω = core_arithmetic_iff_lem_206 b (G.X j ω) := fun ω => by
        unfold CoreArithmeticNs512.coreArithmeticDef_646; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.IsCoreArithmeticLtPred8 c₀ k (j + 1) ω =
          G.π j * G.small (G.coreArithmeticDef_1846 c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.coreArithmeticDef_1846 c₀) (j + 1) = G.coreArithmeticDef_1846 c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.IsCoreArithmeticLtPred8 c₀ k (j + 1) = fun ω => core_arithmetic_iff_lem_206 b (G.R ω) := by
            unfold IsCoreArithmeticLtPred8; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, coreArithmeticDef_1846, mul_assoc]
        · have hh : G.IsCoreArithmeticLtPred8 c₀ k (j + 1) = G.small (G.coreArithmeticDef_1846 c₀) (j + 1) := by
            unfold IsCoreArithmeticLtPred8; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun ω => ?_)) (G.core_arithmetic_ne_lem_140 hc hjn)
      rw [e1, matrix_linear_eq_lem_9940 ω, e2 ω]
    obtain ⟨E, hE, h_le_hyp_11748⟩ := CoreArithmeticNs2578.core_arithmetic_exists_lem_354 b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (CoreArithmeticNs512.coreArithmeticDef_646 G G.R) (G.IsCoreArithmeticLtPred8 c₀ k) hF _ h_eq_hyp_8116 (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152 htop hchain
    refine ⟨E, hE, le_trans h_le_hyp_11748 ?_⟩
    rw [CoreArithmeticNs512.core_arithmetic_lt_of_sum_lem_4]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.PolynomialRingsNs134 := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.PolynomialRingsNs134 + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.PolynomialRingsNs134) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (Fin (G.n + 1) → convexMeasureDef_696 D m) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
    refine ⟨E, hE, le_trans (ConvexMeasureNs72.convex_measure_le_lem_142 _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have h_deriv_hyp_28 : (0 : ℝ) ≤ 2 * m / G.PolynomialRingsNs134 := by positivity
    have h_step_hyp_47068 : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.PolynomialRingsNs134 + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.PolynomialRingsNs134 := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.PolynomialRingsNs134 := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end CoreArithmeticNs3528
end AnalyticZeroFree.Field
