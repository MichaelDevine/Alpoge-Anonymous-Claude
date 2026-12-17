import Proofs.Derivation.DerivationMatrixDet29
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_29516 : auxDef_13238 := by
  intro hA h_step_46096 aux_sym_1012 h_step_21353 hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs h_step_34892 e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).aux_sym_4795 C.N b
  obtain ⟨q, c, hq⟩ := aux_sym_1012 L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, h_step_21078⟩ := h_step_46096 L Ω F t hb hg C h_step_34892 b _ q c hq
  have hdr := h_step_21353 L Ω F t hb hg C b _ q c hq
  have aux_sym_6395 := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨aux_sym_6653, h_step_54001, -⟩ := hC L Ω t hb C.N b d₀ hs.aux_sym_6637.1 hs.aux_sym_6637.2 w hw hwu
  have h_step_37854 : 0 ≤ ∑ j, aux_sym_6360 (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have aux_sym_4200 : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-aux_sym_6360 (b.1 x)) := fun x hx => by
    rw [aux_sym_6360, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, aux_sym_3619] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → aux_sym_6360 (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (aux_decl_273 C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, aux_sym_4200 _ aux_sym_6653, aux_sym_4200 _ hx, ← Real.exp_sub, h_step_54001]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.aux_sym_8606 b
  · rw [if_pos hG] at aux_sym_6395
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, aux_sym_1385]; linarith) _ _ this
  · rw [if_neg hG] at aux_sym_6395
    obtain ⟨p1, h2⟩ := h_step_21078 hG
    refine ⟨p1 _ aux_sym_6395, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end aux_sym_5167.AuxNs6291.AuxNs3879
