module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2752
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem ConvexMeasureNs1756.convex_measure_le_lem_2762 {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (core_arithmetic_eq_lem_15176 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_lt_hyp_1960 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {τ : ℝ} (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : ConvexMeasureNs1756 p n H N' v h_step_hyp_41600 h_zmod_hyp_8 τ) {K : Type} [Field K] (W : ConvexMeasureNs210 K) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2752 H N' v)) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L.E₁ L.R)) ≤ 2 * artinGaloisDef_72 τ (2 * Real.log (H * N') + 2) ∧
      dist (IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2752 H N' (v + p)))
        (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * artinGaloisDef_72 τ (2 * Real.log (H * N') + 2) ∧
      dist (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (coreArithmeticDef_112 H N'))) (IsMvpolyPolyIdealEqZeroPred12 W fun o => (L.E₁ o, h_zmod_hyp_8 o, L.R o, L.R' o)) ≤
        2 * artinGaloisDef_72 τ (2 * Real.log (H * N') + 2) := by
  have h_step_hyp_60450 : (H' : ℤ) ≤ H := by exact_mod_cast h_lt_hyp_1960
  have h_ne_zero_hyp_280 : (0 : ℤ) ≤ H := by positivity
  have prop_fld_520 : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * zmodDef_372 p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have matrix_linear_eq_lem_4296 : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact combinatorics_graph_le_of_zmod_lem_6 W hH hN (combinatorics_graph_eq_lem_926 H N' v) (combinatorics_graph_mem_of_abs_lem_4 hH hN hv1) (E := L.E₁) (R := L.R)
      (ConvexMeasureNs72.convex_measure_eq_lem_6678 L.deriv_norm_eventually_lem.1 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) fun t _ => (t.1, t.2.2.1)) hc h_step_hyp_15398 L.dec
  · exact combinatorics_graph_le_of_zmod_lem_6 W hH hN (combinatorics_graph_eq_lem_926 H N' (v + p)) (combinatorics_graph_mem_of_abs_lem_4 hH hN matrix_linear_eq_lem_4296)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (ConvexMeasureNs72.convex_measure_eq_lem_6678 L.deriv_norm_eventually_lem.1 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc h_step_hyp_15398
      L.matrix_linear_eq_zero_lem_1628
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (IsPrimeLePred116 (coreArithmeticDef_112 H N')) := ⟨coreArithmeticDef_112 H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, h_zmod_hyp_8 o, L.R o, L.R' o) :=
      ConvexMeasureNs72.convex_measure_eq_lem_6678 L.deriv_norm_eventually_lem.1 h_step_hyp_59994.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have diff_on_diff_exists_lem_8 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := log_le_lem_746 hM hk
      push_cast at this
      exact this
    refine combinatorics_graph_le_of_log_card_lem_2 W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) h_step_hyp_15398 hf hg (diff_on_diff_exists_lem_8 _ ?_) (diff_on_diff_exists_lem_8 _ ?_)
    · rw [Finset.card_univ, card_eq_lem_316 hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * zmodDef_372 p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (zmodDef_372 p n H N' * zmodDef_372 p n H N'))
          = (p ^ (n + 1) * zmodDef_372 p n H N') * (p ^ n * zmodDef_372 p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end AnalyticZeroFree
