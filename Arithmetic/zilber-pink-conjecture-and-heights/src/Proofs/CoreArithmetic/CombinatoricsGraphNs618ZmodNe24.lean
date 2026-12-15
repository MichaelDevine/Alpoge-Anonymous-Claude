module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogCardSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem zmod_ne_lem_24 {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → ZMod q₁} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (h_witt_hyp_30 : m ≤ mvpolyPolyMvpolyDef_40) :
    ∃ E₆ E' : towerBound → ZMod m, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E') ∧
      Indep E' (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) E₆) ∧
      card_abs_prod_le_lem (fun ω => E₆ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) ≤ (m : ℝ) / mvpolyPolyMvpolyDef_40 := by
  classical
  obtain ⟨hX, hY, h_step_hyp_10006⟩ := convex_measure_iff_lem_102.1 hXY
  set Z : towerBound → ZMod q₁ := mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z ∧ Indep Z Y := by
    exact Indep.wittSubspaceDef_454 hX h_step_hyp_10006 fun y : ZMod mvpolyPolyMvpolyDef_40 => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨h_step_hyp_10224, h_step_hyp_49230, h_step_hyp_32744⟩ := sum_eq_zero_of_submodule_card_lem (ZMod m) hXY.1
  obtain ⟨F', hF', h_step_hyp_61282⟩ := sum_eq_zero_of_submodule_card_lem (ZMod m) (hXY.1.mvpoly_poly_eq_lem_28 h_step_hyp_49230.1)
  have hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z Y) h_step_hyp_10224) := by
    refine convex_measure_iff_lem_102.2 ⟨convex_measure_iff_lem_102.2 ⟨IsConvexMeasureExistsPred82.1, hY, IsConvexMeasureExistsPred82.2⟩, h_step_hyp_49230, ?_⟩
    refine (h_step_hyp_32744.symm).mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    simp [h_step_hyp_32496, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e.1, e.2]
  have hB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z Y) h_step_hyp_10224) F') := by
    refine convex_measure_iff_lem_102.2 ⟨hA, hF', ?_⟩
    refine (h_step_hyp_61282.symm).mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    simp [h_step_hyp_32496, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod mvpolyPolyMvpolyDef_40) × ZMod m) × ZMod m ≃ (ZMod mvpolyPolyMvpolyDef_40 × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Y F') (mvpoly_poly_eq_lem_28 Z h_step_hyp_10224)) := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hB eqv
    exact this
  obtain ⟨h_step_hyp_59144, h_ne_hyp_228, hind⟩ := convex_measure_iff_lem_102.1 hC
  obtain ⟨-, -, h_step_hyp_51406⟩ := convex_measure_iff_lem_102.1 h_ne_hyp_228
  obtain ⟨-, -, h_step_hyp_34542⟩ := convex_measure_iff_lem_102.1 h_step_hyp_59144
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := ConvexMeasureNs1740.IsZmodZmodLtPred16 m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z h_step_hyp_10224 with h_ne_zero_hyp_1092
  set E' := ConvexMeasureNs1740.IsZmodZmodLtPred16 m (mvpolyPolyMvpolyDef_40 / m) (fun v : ℕ => (v : ZMod m)) Y F' with h_exp_le_hyp_114
  have u₆ : MatrixLinearNs1134 E₆ := ConvexMeasureNs1740.convex_measure_prop_of_card_zmod_lem_50 (ZMod.card m) (Nat.mul_div_le q₁ m) hψ IsConvexMeasureExistsPred82.1 h_step_hyp_49230 h_step_hyp_51406
  have u' : MatrixLinearNs1134 E' := ConvexMeasureNs1740.convex_measure_prop_of_card_zmod_lem_50 (ZMod.card m) (Nat.mul_div_le mvpolyPolyMvpolyDef_40 m) hψ hY hF' h_step_hyp_34542
  have f₆ : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 Z) E₆) (mvpoly_poly_eq_lem_28 Z h_step_hyp_10224) := by
    intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    simp [h_ne_zero_hyp_1092, ConvexMeasureNs1740.IsZmodZmodLtPred16, core_arithmetic_iff_lem_206, e.1, e.2]
  have f' : IsConvexMeasureEqPred184 E' (mvpoly_poly_eq_lem_28 Y F') := by
    intro ω ω' e
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
    simp [h_exp_le_hyp_114, ConvexMeasureNs1740.IsZmodZmodLtPred16, e.1, e.2]
  have h_inj_hyp_40 : Indep E' (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 Z) E₆) := hind.mono f' f₆
  have h_step_hyp_56880 : Indep E₆ E' := (h_inj_hyp_40.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 (core_arithmetic_iff_lem_206 Z) E₆)).symm
  refine ⟨E₆, E', convex_measure_iff_lem_102.2 ⟨u₆, u', h_step_hyp_56880⟩, h_inj_hyp_40, ?_, ?_⟩
  · refine (ConvexMeasureNs1740.log_card_sum_le_lem_26 (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_ne_zero_hyp_1092, ConvexMeasureNs1740.convex_measure_eq_of_zmod_lem_516 hlt]
      simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, ZMod.natCast_mod]
    · rw [ConvexMeasureNs1740.convex_measure_le_of_zmod_lem_120 IsConvexMeasureExistsPred82.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (ConvexMeasureNs1740.log_card_sum_le_lem_26 (B := fun ω => m * (mvpolyPolyMvpolyDef_40 / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_exp_le_hyp_114, ConvexMeasureNs1740.convex_measure_eq_of_zmod_lem_516 hlt]
      simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, ZMod.natCast_mod]
    · rw [ConvexMeasureNs1740.convex_measure_le_of_zmod_lem_120 hY (Nat.mul_div_le mvpolyPolyMvpolyDef_40 m)]
      have h1 : mvpolyPolyMvpolyDef_40 - m * (mvpolyPolyMvpolyDef_40 / m) < m := by
        have := Nat.mod_lt mvpolyPolyMvpolyDef_40 hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < mvpolyPolyMvpolyDef_40 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne mvpolyPolyMvpolyDef_40)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem zmod_ne_lem_96 {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → ZMod q₁} {Y : towerBound → ZMod mvpolyPolyMvpolyDef_40}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {m : ℕ} [NeZero m] {E₆ E' : towerBound → ZMod m} (v : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    card_abs_prod_le_lem (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 Y ω)) ω) ≤
      card_abs_prod_le_lem (fun ω => E₆ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) ω) +
        card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) + 12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := convex_measure_iff_lem_102.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 Y ω)) ω →
      (E₆ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) ω ∨ E' ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) ∨
        q₁ - 6 * mvpolyPolyMvpolyDef_40 ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < mvpolyPolyMvpolyDef_40 := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_15176
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (mvpolyPolyDef_12 X (fun ω => 6 * core_arithmetic_iff_lem_206 Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have polynomial_rings_eq_lem_2610 : (mvpolyPolyDef_12 X (fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((mvpolyPolyDef_12 X (fun ω => 6 * core_arithmetic_iff_lem_206 Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((mvpolyPolyDef_12 X (fun ω => (v : ℤ) * core_arithmetic_iff_lem_206 Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, polynomial_rings_eq_lem_2610]
    push_cast [Nat.cast_sub core_arithmetic_eq_lem_15176]
    ring
  have hW : card_abs_prod_le_lem (fun ω => q₁ - 6 * mvpolyPolyMvpolyDef_40 ≤ (X ω).val) ≤ 12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ := by
    rw [ConvexMeasureNs1740.convex_measure_le_of_zmod_lem_120 hX (Nat.sub_le q₁ (6 * mvpolyPolyMvpolyDef_40))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * mvpolyPolyMvpolyDef_40) ≤ 12 * mvpolyPolyMvpolyDef_40 := by omega
    exact_mod_cast h12
  exact (ConvexMeasureNs1740.log_card_sum_le_lem_26 key).trans ((ConvexMeasureNs1740.abs_le_lem_1824 _ _).trans
    (add_le_add (ConvexMeasureNs1740.abs_le_lem_1824 _ _) hW))

end AnalyticZeroFree
