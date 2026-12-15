module

public import Proofs.ConvexMeasure.AnalyticZeroFreeZmodZmod64

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs540
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def zmodDef_290 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (zmodZmodDef_244 P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [zmodZmodDef_244]
  right_inv c := by simp [zmodZmodDef_244]

def zmodDef_126 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, zmodZmodDef_110 P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((zmodZmodDef_64 P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [zmodZmodDef_110]
  right_inv c := by simp [zmodZmodDef_110]

def zmodDef_306 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((zmodZmodDef_64 P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((zmodZmodDef_64 P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem zmod_le_lem_96 (h_step_hyp_61992 : 0 < Ω) (a : ZMod q) : zmodZmodDef_64 P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ h_step_hyp_61992)

theorem convex_measure_le_of_zmod_lem_58 [NeZero q] [NeZero D] (hP : 1 ≤ P) (h_step_hyp_61992 : 1 ≤ Ω) {X'' : towerBound → ZMod q} {Y₀ : towerBound → ZMod D}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X'' Y₀)) :
    card_abs_prod_le_lem (fun ω => ¬ CoreArithmeticNs3170 P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have h_lt_hyp_1788 : 0 < Ω := h_step_hyp_61992
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have h_step_hyp_15138 : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have h_le_hyp_11972 : (0 : ℝ) < Ω := by exact_mod_cast h_lt_hyp_1788
  have h_step_hyp_14296 : (1 : ℝ) ≤ Ω := by exact_mod_cast h_step_hyp_61992
  have h_le_hyp_12776 : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => zmodZmodDef_244 P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (convex_measure_eq_lem_4216 (zmodDef_290 P))
  have h_tendsto_hyp_104 : MatrixLinearNs1134 (fun ω => zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X'') (E' := fun ω => zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω))
      (hU.comp (convex_measure_eq_lem_4216 (zmodDef_126 P Ω)))
  have hA : card_abs_prod_le_lem (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (card_le_lem_816 hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.1.val < P * c.2.val).card
          ≤ (Finset.range (P * D) ×ˢ (Finset.univ : Finset (ZMod D))).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1.val, c.2))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, and_true, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_of_lt_of_le hc (Nat.mul_le_mul_left P (ZMod.val_lt _).le)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext (ZMod.val_injective _ h1) h2
        _ = P * D * D := by simp [Finset.card_product, ZMod.card]
    · rw [h_le_hyp_12776, div_le_div_iff₀ (mul_pos hqp h_step_hyp_15138) hqp]; push_cast; nlinarith [hqp, h_step_hyp_15138]
  have hB : card_abs_prod_le_lem (fun ω => (Y₀ ω).val < zmodZmodDef_64 P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (card_le_lem_816 hU (fun c : ZMod q × ZMod D => c.2.val < zmodZmodDef_64 P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < zmodZmodDef_64 P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (zmod_le_lem_96 P Ω h_lt_hyp_1788 c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [h_le_hyp_12776, div_le_div_iff₀ (mul_pos hqp h_step_hyp_15138) h_step_hyp_15138]; push_cast; nlinarith [hqp, h_step_hyp_15138]
  have hC : card_abs_prod_le_lem (fun ω => P * (zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (card_le_lem_816 h_tendsto_hyp_104 (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod D => P * c.val % Ω < P).card
          ≤ (Finset.range (P * D / Ω + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun c => P * c.val / Ω)
            · intro c _
              simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left P (ZMod.val_lt c).le))
            · intro c hc c' hc' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc hc'
              have h' : P * c.val / Ω = P * c'.val / Ω := h
              have K := Nat.div_add_mod (P * c.val) Ω
              have K' := Nat.div_add_mod (P * c'.val) Ω
              rw [h'] at K
              apply ZMod.val_injective
              rcases lt_trichotomy c.val c'.val with hl | he | hg
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hl)
                rw [Nat.mul_succ] at this
                omega
              · exact he
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hg)
                rw [Nat.mul_succ] at this
                omega
        _ = P * D / Ω + 1 := Finset.card_range _
    · rw [ZMod.card, div_le_iff₀ h_step_hyp_15138]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : card_abs_prod_le_lem (fun ω => D ≤ (Y₀ ω).val + zmodZmodDef_64 P Ω (zmodZmodDef_244 P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (card_le_lem_816 hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + zmodZmodDef_64 P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + zmodZmodDef_64 P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := zmod_le_lem_96 P Ω h_lt_hyp_1788 c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [h_le_hyp_12776, div_le_div_iff₀ (mul_pos hqp h_step_hyp_15138) h_step_hyp_15138]; push_cast; nlinarith [hqp, h_step_hyp_15138]
  have hsub : ∀ ω, ¬ CoreArithmeticNs3170 P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < zmodZmodDef_64 P Ω (X'' ω)) ∨
        P * (zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + zmodZmodDef_64 P Ω (zmodZmodDef_244 P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [CoreArithmeticNs3170, not_and_or, not_le, not_lt] at h
    tauto
  have h_le_hyp_8378 := le_trans (convex_measure_le_lem_3416 hsub) (convex_measure_ne_lem_36 _ _)
  have h_lt_hyp_20 := convex_measure_ne_lem_36 (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < zmodZmodDef_64 P Ω (X'' ω))
    (fun ω => P * (zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have polynomial_rings_le_lem_644 := convex_measure_ne_lem_36 (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < zmodZmodDef_64 P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have h_deriv_hyp_28 : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have h_step_hyp_47068 : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end ConvexMeasureNs540
end AnalyticZeroFree
