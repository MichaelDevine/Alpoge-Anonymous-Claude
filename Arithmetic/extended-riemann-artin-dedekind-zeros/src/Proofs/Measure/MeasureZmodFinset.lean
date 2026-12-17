module

public import Proofs.Measure.MeasureZmodFinset4

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs1826
open aux_sym_4249 aux_sym_4249.aux_sym_1256 MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def auxDef_10220 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (zmodDef_262 P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [zmodDef_262]
  right_inv c := by simp [zmodDef_262]

def zmodDef_103 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, zmodDef_110 P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((zmodDef_51 P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [zmodDef_110]
  right_inv c := by simp [zmodDef_110]

def aux_sym_8386 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((zmodDef_51 P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((zmodDef_51 P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem lt_of_zmod_lem_13 (h_step_54887 : 0 < Ω) (a : ZMod q) : zmodDef_51 P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ h_step_54887)

theorem le_of_zmod_lem_21 [NeZero q] [NeZero D] (hP : 1 ≤ P) (h_step_54887 : 1 ≤ Ω) {X'' : aux_sym_1797 → ZMod q} {Y₀ : aux_sym_1797 → ZMod D}
    (hU : AuxNs2909 (aux_sym_352 X'' Y₀)) :
    aux_sym_297 (fun ω => ¬ aux_sym_8606 P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have h_step_43206 : 0 < Ω := h_step_54887
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have h_step_13365 : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have h_step_42989 : (0 : ℝ) < Ω := by exact_mod_cast h_step_43206
  have h_step_12600 : (1 : ℝ) ≤ Ω := by exact_mod_cast h_step_54887
  have h_step_45902 : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : AuxNs2909 (aux_sym_352 (fun ω => zmodDef_262 P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (aux_lem_18682 (auxDef_10220 P))
  have h_step_39829 : AuxNs2909 (fun ω => zmodDef_110 P Ω (X'' ω) (Y₀ ω)) :=
    aux_sym_1069.aux_sym_10511 (E := X'') (E' := fun ω => zmodDef_110 P Ω (X'' ω) (Y₀ ω))
      (hU.comp (aux_lem_18682 (zmodDef_103 P Ω)))
  have hA : aux_sym_297 (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (card_le_of_finset_lem_41 hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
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
    · rw [h_step_45902, div_le_div_iff₀ (mul_pos hqp h_step_13365) hqp]; push_cast; nlinarith [hqp, h_step_13365]
  have hB : aux_sym_297 (fun ω => (Y₀ ω).val < zmodDef_51 P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (card_le_of_finset_lem_41 hU (fun c : ZMod q × ZMod D => c.2.val < zmodDef_51 P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < zmodDef_51 P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (lt_of_zmod_lem_13 P Ω h_step_43206 c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [h_step_45902, div_le_div_iff₀ (mul_pos hqp h_step_13365) h_step_13365]; push_cast; nlinarith [hqp, h_step_13365]
  have hC : aux_sym_297 (fun ω => P * (zmodDef_110 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (card_le_of_finset_lem_41 h_step_39829 (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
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
    · rw [ZMod.card, div_le_iff₀ h_step_13365]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : aux_sym_297 (fun ω => D ≤ (Y₀ ω).val + zmodDef_51 P Ω (zmodDef_262 P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (card_le_of_finset_lem_41 hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + zmodDef_51 P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + zmodDef_51 P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := lt_of_zmod_lem_13 P Ω h_step_43206 c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [h_step_45902, div_le_div_iff₀ (mul_pos hqp h_step_13365) h_step_13365]; push_cast; nlinarith [hqp, h_step_13365]
  have hsub : ∀ ω, ¬ aux_sym_8606 P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < zmodDef_51 P Ω (X'' ω)) ∨
        P * (zmodDef_110 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + zmodDef_51 P Ω (zmodDef_262 P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [aux_sym_8606, not_and_or, not_le, not_lt] at h
    tauto
  have h_step_29993 := le_trans (aux_le_lem_8408 hsub) (aux_le_lem_3054 _ _)
  have h_step_832 := aux_le_lem_3054 (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < zmodDef_51 P Ω (X'' ω))
    (fun ω => P * (zmodDef_110 P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have aux_sym_3777 := aux_le_lem_3054 (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < zmodDef_51 P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have h_step_51736 : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have h_step_41587 : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end AuxNs1826
end aux_sym_9833
