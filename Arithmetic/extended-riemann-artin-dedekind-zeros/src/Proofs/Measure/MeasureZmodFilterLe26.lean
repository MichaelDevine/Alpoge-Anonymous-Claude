module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureMatrixZmodLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs6057

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem le_of_zmod_card_lem_2 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (P : aux_sym_1797 → (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (R : aux_sym_1797 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (hPR : AuxNs2909 fun o => (P o, R o)) :
    aux_sym_297 (fun o => zmodDef_66 (zmodDef_292 (P o).2 (R o).2) (aux_decl_980 v (lift (zmodDef_292 (P o).1 (R o).1))) ≠
             zmodDef_292 (zmodDef_66 (P o).2 (aux_decl_980 v (lift (P o).1))) (zmodDef_66 (R o).2 (aux_decl_980 v (lift (R o).1)))) ≤
      sc.T ^ (-3 : ℝ) := by
  classical
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_2708 : 0 < sc.T ^ 4 := by positivity
  have aux_sym_8118 : ∀ α, AuxNs2909 (aux_sym_352 (fun o => (P o).1 α) (fun o => (R o).1 α)) := fun α => by
    refine aux_lem_24513 (f := fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) ×
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.1.1 α, c.2.1 α)) ?_ _ hPR
    refine aux_lem_30302
      (AddMonoidHom.mk' (fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.1.1 α, c.2.1 α)) fun _ _ => rfl) ?_
    rintro ⟨a, b⟩
    exact ⟨((Pi.single α a, 0), (Pi.single α b, 0)), by simp⟩
  have aux_sym_3777 : ∀ α, AuxNs2909 (aux_sym_352 (fun o => (R o).2 α) (fun o => (R o).1)) := fun α => by
    refine aux_lem_24513 (f := fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) ×
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.2.2 α, c.2.1)) ?_ _ hPR
    refine aux_lem_30302
      (AddMonoidHom.mk' (fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.2.2 α, c.2.1)) fun _ _ => rfl) ?_
    rintro ⟨a, z⟩
    exact ⟨((0, 0), (z, Pi.single α a)), by simp⟩
  let B₁ : Φ × Fin (r + 1) → aux_sym_1797 → Prop := fun α ω =>
    ((((P ω).1 α + (((((R ω).1 α).val : ℕ) : ℤ) : ZMod (Q' α))).val : ℕ) : ℤ) ≠
      (((P ω).1 α).val : ℤ) + (((R ω).1 α).val : ℤ)
  let B₂ : Φ × Fin (r + 1) → aux_sym_1797 → Prop := fun α ω =>
    ((((R ω).2 α + ((aux_decl_980 v (lift (R ω).1) α : ℤ) : ZMod (q α))).val : ℕ) : ℤ) ≠
      (((R ω).2 α).val : ℤ) + aux_decl_980 v (lift (R ω).1) α
  have hB₁ : ∀ α, aux_sym_297 (B₁ α) ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hu := aux_sym_3104.1 (aux_sym_8118 α)
    have hi : Indep (fun o => (P o).1 α) (fun o => ((((R o).1 α).val : ℕ) : ℤ)) :=
      hu.2.2.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have hb : ∀ ω, |(((((R ω).1 α).val : ℕ) : ℤ) : ℝ)| ≤ q' α := fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
    refine (zmod_le_lem_42 hu.1 hi hb).trans ?_
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q' α)))]
    rw [inv_mul_eq_div, le_div_iff₀ aux_sym_2708]
    exact hQ' α
  have hF : ∀ α ω, |(aux_decl_980 v (lift (R ω).1) α : ℝ)| ≤ q α / sc.T ^ 4 := fun α ω => by
    have h := sum_le_lem_53 v aux_sym_6589 (fun l => lift (R ω).1 (α.1, l)) (fun l => (q' (α.1, l) : ℝ))
      (fun l => ⟨Int.natCast_nonneg _, by
        show ((((R ω).1 (α.1, l)).val : ℤ) : ℝ) ≤ _
        rw [Int.cast_natCast]
        exact_mod_cast (ZMod.val_lt _).le⟩) α.2
    refine h.trans ?_
    have key : ∀ β, (3 : ℝ) ^ r * q' β ≤ q α / sc.T ^ 4 / (r + 1) := fun β => by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ aux_sym_2708]
      calc (3 : ℝ) ^ r * q' β * (r + 1) * sc.T ^ 4 = 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 := by ring
        _ ≤ (q α : ℝ) := hq α β
    rw [Finset.mul_sum]
    calc ∑ l : Fin (r + 1), (3 : ℝ) ^ r * q' (α.1, l) ≤ ∑ _l : Fin (r + 1), q α / sc.T ^ 4 / (r + 1) :=
          Finset.sum_le_sum fun l _ => key _
      _ = q α / sc.T ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          push_cast
          ring
  have hB₂ : ∀ α, aux_sym_297 (B₂ α) ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hu := aux_sym_3104.1 (aux_sym_3777 α)
    have hi : Indep (fun o => (R o).2 α) (fun o => aux_decl_980 v (lift (R o).1) α) :=
      hu.2.2.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    refine (zmod_le_lem_42 hu.1 hi (hF α)).trans ?_
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_div, mul_comm, ← div_div, div_self aux_sym_2439.ne', one_div]
  have hsub : ∀ o, zmodDef_66 (zmodDef_292 (P o).2 (R o).2) (aux_decl_980 v (lift (zmodDef_292 (P o).1 (R o).1))) ≠
      zmodDef_292 (zmodDef_66 (P o).2 (aux_decl_980 v (lift (P o).1))) (zmodDef_66 (R o).2 (aux_decl_980 v (lift (R o).1))) →
      ∃ α, B₁ α o ∨ B₂ α o := fun o aux_sym_8036 => by
    by_contra hg
    push Not at hg
    apply aux_sym_8036
    have hl : lift (zmodDef_292 (P o).1 (R o).1) = lift (P o).1 + lift (R o).1 := by
      funext β
      have e := (hg β).1
      simp only [B₁, ne_eq, not_not, Int.cast_natCast] at e
      simpa [lift, zmodDef_292] using e
    rw [hl, aux_eq_lem_13500]
    funext α
    have e := (hg α).2
    simp only [B₂, ne_eq, not_not] at e
    simp only [zmodDef_66, zmodDef_292, Pi.add_apply]
    have e' : ((((R o).2 α + ((aux_decl_980 v (lift (R o).1) α : ℤ) : ZMod (q α))).val : ℕ) : ZMod (Q α)) =
        ((((R o).2 α).val : ℤ) + aux_decl_980 v (lift (R o).1) α : ℤ) := by
      rw [← e, Int.cast_natCast]
    rw [e']
    push_cast
    ring
  have hsum : ∑ α : Φ × Fin (r + 1), (aux_sym_297 (B₁ α) + aux_sym_297 (B₂ α)) ≤
      Fintype.card (Φ × Fin (r + 1)) * (2 * (sc.T ^ 4)⁻¹) := by
    calc ∑ α : Φ × Fin (r + 1), (aux_sym_297 (B₁ α) + aux_sym_297 (B₂ α)) ≤ ∑ _α : Φ × Fin (r + 1), 2 * (sc.T ^ 4)⁻¹ :=
          Finset.sum_le_sum fun α _ => by linarith [hB₁ α, hB₂ α]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    norm_num
  have hs0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos h_step_41466 _
  have aux_sym_4074 : 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) < 2 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hs0.le (by norm_num)
    rw [hs] at h1
    have h2 : (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ 5000 :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (not_lt.2 (h2.trans hT)) h1
  have h2s : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have h_step_24212 : (2 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (999 : ℕ) :=
      aux_sym_4074.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (999 : ℕ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_24212 hs0.le
      _ = sc.T := by rw [← pow_succ, hs]
  calc aux_sym_297 (fun o => _) ≤ aux_sym_297 (fun o => ∃ α, B₁ α o ∨ B₂ α o) := aux_le_lem_4289 hsub
    _ ≤ ∑ α, aux_sym_297 (fun o => B₁ α o ∨ B₂ α o) := sum_le_lem_134 _
    _ ≤ ∑ α : Φ × Fin (r + 1), (aux_sym_297 (B₁ α) + aux_sym_297 (B₂ α)) :=
        Finset.sum_le_sum fun α _ => aux_le_lem_6397 _ _
    _ ≤ Fintype.card (Φ × Fin (r + 1)) * (2 * (sc.T ^ 4)⁻¹) := hsum
    _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (sc.T ^ 4)⁻¹) := by gcongr
    _ ≤ sc.T * (sc.T ^ 4)⁻¹ := by nlinarith [inv_pos.2 aux_sym_2708]
    _ = sc.T ^ (-3 : ℝ) := by
        rw [Real.rpow_neg h_step_41466.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp

end aux_sym_10207.aux_sym_86.AuxNs6057
