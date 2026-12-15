module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

namespace ConvexMeasureNs934

def mvpoly_poly_eq_lem {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : convexMeasureDef_696 D M × convexMeasureDef_696 D M₀) : convexMeasureDef_696 D M₀ :=
  fun j => mvpoly_poly_eq_lem M₀ (p.1 j, p.2 j)

def idealNormIdealDef_2 {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // mvpoly_poly_eq_lem M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [mvpoly_poly_eq_lem, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [mvpoly_poly_eq_lem, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [mvpoly_poly_eq_lem] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def IsZmodEqPred22 {D : Type} {M M₀ : ℕ} (c : convexMeasureDef_696 D M₀) :
    {p : convexMeasureDef_696 D M × convexMeasureDef_696 D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // mvpoly_poly_eq_lem M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem convex_measure_prop_lem_720 {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    CoreArithmeticNs118 (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (IsZmodEqPred22 c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (idealNormIdealDef_2 h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem card_zmod_le_lem_46 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem card_zmod_le_lem_36 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert card_zmod_le_lem_46 h

end ConvexMeasureNs934

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem card_ne_lem_2 (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : towerBound → convexMeasureDef_696 D M)
    (hX : MatrixLinearNs1134 X) :
    ∃ X' : towerBound → convexMeasureDef_696 D M₀, MatrixLinearNs1134 X' ∧
      card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 b (X o) ≠ core_arithmetic_iff_lem_206 b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (convexMeasureDef_696 D M₀) hX.1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hX, hY, hYX.symm⟩
  have hU : MatrixLinearNs1134 (fun o => ConvexMeasureNs934.map M₀ (X o, Y o)) := MatrixLinearNs1134.comp hP (ConvexMeasureNs934.convex_measure_prop_lem_720 h)
  refine ⟨fun o => ConvexMeasureNs934.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, core_arithmetic_iff_lem_206 b (X o) ≠ core_arithmetic_iff_lem_206 b (ConvexMeasureNs934.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o coeff_ne_zero_of_val_lem
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    apply coeff_ne_zero_of_val_lem
    unfold AnalyticZeroFree.Field.core_arithmetic_iff_lem_206
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := core_arithmetic_eq_lem_7230 j (Finset.mem_univ j)
    simp only [ConvexMeasureNs934.map, ConvexMeasureNs934.mvpoly_poly_eq_lem, if_pos hj, ZMod.val_cast_of_lt hj]
  have h_step_hyp_46074 : ∀ j, card_abs_prod_le_lem (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have h_step_hyp_25760 : MatrixLinearNs1134 (fun o => X o j) :=
      MatrixLinearNs1134.comp hX (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_3454 h_step_hyp_25760 (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, ConvexMeasureNs934.card_zmod_le_lem_36 h, Nat.cast_sub h]
    convert hs
  calc card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 b (X o) ≠ core_arithmetic_iff_lem_206 b (ConvexMeasureNs934.map M₀ (X o, Y o)))
      ≤ card_abs_prod_le_lem (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), card_abs_prod_le_lem (fun o => M₀ ≤ (X o j).val) := by
        unfold PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem
        have h_closed_hyp_32 : {ω : towerBound | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [h_closed_hyp_32]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [h_step_hyp_46074, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end AnalyticZeroFree.Field.Quantitative
