module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {m : ℕ} [NeZero m]

theorem ConvexMeasureNs634.mono {τ τ' : ℝ} {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V) (hτ : τ ≤ τ') : ConvexMeasureNs634 τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem ConvexMeasureNs634.deriv_norm_eventually_lem {τ : ℝ} {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V) : MatrixLinearNs1134 E :=
  h.1

theorem ConvexMeasureNs634.convex_measure_eq_zero_lem_774 {τ τ' : ℝ} {E E' : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V) (h' : ConvexMeasureNs634 τ' E' V) :
    card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ matrixLinearDef_666 m V ω} ∪ {ω | E' ω ≠ matrixLinearDef_666 m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) = CoreArithmeticInjNs2.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ CoreArithmeticInjNs2.real ({ω | E ω ≠ matrixLinearDef_666 m V ω} ∪ {ω | E' ω ≠ matrixLinearDef_666 m V ω}) := measureReal_mono hsub
    _ ≤ CoreArithmeticInjNs2.real {ω | E ω ≠ matrixLinearDef_666 m V ω} + CoreArithmeticInjNs2.real {ω | E' ω ≠ matrixLinearDef_666 m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem prime_exists_lem_16 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    ∃ E : towerBound → ZMod m, ConvexMeasureNs634 ((m : ℝ) / q) E (core_arithmetic_iff_lem_206 X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_eq_hyp_4346⟩ := sum_eq_zero_of_submodule_card_lem (ZMod m) hX.1
  have hXZ : Indep X Z := h_eq_hyp_4346.symm
  set k := q / m with hk
  have artin_galois_eq_lem_8704 : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : towerBound → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have h_step_hyp_24332 : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have h_card_hyp_132 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 artin_galois_eq_lem_8704
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have h_step_hyp_41594 : card_abs_prod_le_lem (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [convex_measure_eq_lem_1192 hX B, ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
    congr 2
    convert h_step_hyp_24332
  have h_ne_hyp_448 : ∀ c : ZMod m, card_abs_prod_le_lem (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [convex_measure_eq_lem_1192 hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
    congr 2
    convert h_card_hyp_132 c
  have hloc : Loc E := (hX.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.1).convex_measure_eq_lem_7476 fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      measurable_abs_eq_lem_6 (hX.1.convex_measure_eq_lem_7476 (convex_measure_exists_lem_434 X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := convex_measure_eq_lem_6808 hXZ B (fun z => z = c)
    have hZc := IsConvexMeasureExistsPred82.2 c
    calc card_abs_prod_le_lem (fun ω => E ω = c) = CoreArithmeticInjNs2.real {ω | E ω = c} := rfl
      _ = CoreArithmeticInjNs2.real {ω | B (X ω) ∧ Z ω = c} + CoreArithmeticInjNs2.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = card_abs_prod_le_lem (fun ω => B (X ω)) * card_abs_prod_le_lem (fun ω => Z ω = c) +
          card_abs_prod_le_lem (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [h_step_hyp_41594, hZc, h_ne_hyp_448 c, ZMod.card, Nat.cast_sub artin_galois_eq_lem_8704, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast]
    calc card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) = CoreArithmeticInjNs2.real {ω | E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω} := rfl
      _ ≤ CoreArithmeticInjNs2.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := h_step_hyp_41594
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end AnalyticZeroFree
