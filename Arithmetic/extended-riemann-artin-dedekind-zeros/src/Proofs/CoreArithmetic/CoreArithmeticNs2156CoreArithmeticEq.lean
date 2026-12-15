module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2156

open ArtinDedekindLSeries.CoreArithmeticNs2200

theorem core_arithmetic_eq_lem_2538 (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem core_arithmetic_lt_lem_442 (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem core_arithmetic_eq_lem_11150 {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem core_arithmetic_eq_lem_15032 {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (IsZmodZmodEqPred20 X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [IsZmodZmodEqPred20]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_dvd_lem_128 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, h] <;> rfl

theorem core_arithmetic_eq_lem_3734 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, h] <;> rfl

theorem combinatorics_graph_eq_lem_2910 (a : ℕ) (q : σ → ℕ) (i : h_step_hyp_49496) : e.matrix_linear_prop_lem_860 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem exp_eq_zero_lem (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.convexMeasureDef_702 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [CombinatoricsGraphPairNs.ex, h] <;> rfl

theorem combinatorics_graph_eq_lem_158 (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.convexMeasureDef_160 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [CombinatoricsGraphPairNs.ex, h] <;> rfl

theorem zmod_eq_lem_848 (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (i : h_step_hyp_49496) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [CombinatoricsGraphPairNs.ex, Equiv.symm_apply_apply]

theorem core_arithmetic_lt_lem_450 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (X : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.convexMeasureDef_160 a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (core_arithmetic_eq_lem_3734 e a q π)
  have log_height_le_lem_26 : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, log_height_le_lem_26] at hm
  unfold CombinatoricsGraphPairNs.convexMeasureDef_160
  omega

theorem core_arithmetic_eq_lem_432 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (X' : Box (e.matrix_linear_prop_lem_860 a Q))
    (D : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) (mvpoly_poly_ideal_exists_lem_42 : (X' (e.up π)).val + (D (e.up π)).val < e.matrix_linear_prop_lem_860 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.matrix_linear_prop_lem_860 a Q (e.lo π)) :
    ((e.convexMeasureDef_160 a (IsZmodZmodEqPred20 X' D) π : ℕ) : ℤ) = e.convexMeasureDef_160 a X' π +
      ((e.convexMeasureDef_160 a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (core_arithmetic_lt_lem_442 (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [CombinatoricsGraphPairNs.convexMeasureDef_160, core_arithmetic_eq_lem_15032 X' D _ mvpoly_poly_ideal_exists_lem_42, core_arithmetic_eq_lem_15032 X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem inj_prop_lem_132 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have mvpoly_poly_ideal_exists_lem_42 := congrFun hXY (e.up π)
    rw [combinatorics_graph_eq_lem_158, combinatorics_graph_eq_lem_158] at hlo
    rw [exp_eq_zero_lem, exp_eq_zero_lem] at mvpoly_poly_ideal_exists_lem_42
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : e.convexMeasureDef_160 a X π = e.convexMeasureDef_160 a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha X π), ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha Y π)] at h
    have h_eq_hyp_1262 : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := polynomial_rings_le_of_mvpoly_poly_lem_152
    obtain ⟨hxy, absDef_164⟩ := core_arithmetic_eq_lem_11150 ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) h_eq_hyp_1262
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.convexMeasureDef_702 a w X π + (X (e.lo π)).val + w * (e.convexMeasureDef_160 a X π : ℤ) := by
      unfold CombinatoricsGraphPairNs.convexMeasureDef_702; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.convexMeasureDef_702 a w Y π + (Y (e.lo π)).val + w * (e.convexMeasureDef_160 a Y π : ℤ) := by
      unfold CombinatoricsGraphPairNs.convexMeasureDef_702; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, polynomial_rings_le_of_mvpoly_poly_lem_152]
      push_cast
      rw [mvpoly_poly_ideal_exists_lem_42]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have h_det_hyp_82 : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (core_arithmetic_dvd_lem_128 e a q π)
    have h_mem_hyp_1758 : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (core_arithmetic_dvd_lem_128 e a q π)
    have log_height_le_lem_26 := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_det_hyp_82),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_mem_hyp_1758)] at log_height_le_lem_26
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [log_height_le_lem_26, absDef_164]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have coreArithmeticDef_2274 := congrFun hXY (e (Sum.inr j))
    rw [zmod_eq_lem_848, zmod_eq_lem_848] at coreArithmeticDef_2274
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (combinatorics_graph_eq_lem_2910 e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (combinatorics_graph_eq_lem_2910 e a q j)
    have h := congrArg ZMod.val coreArithmeticDef_2274
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem card_eq_lem_454 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) :
    Fintype.card (Box (e.matrix_linear_prop_lem_860 a q)) = Fintype.card (Box q) := by
  letI : Fintype h_step_hyp_49496 :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.matrix_linear_prop_lem_860 a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.matrix_linear_prop_lem_860 a q (e.up π) * e.matrix_linear_prop_lem_860 a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [core_arithmetic_dvd_lem_128, core_arithmetic_eq_lem_3734, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => combinatorics_graph_eq_lem_2910 e a q j

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2156
