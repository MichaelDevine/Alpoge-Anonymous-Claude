import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_sym_5008 : auxDef_2450 := by
  intro aux_sym_4070 sp aux_sym_6979 en aux_sym_1771 aux_sym_9054 I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 _ _ k₀ F₀ aux_sym_7787 _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := aux_sym_4070.clear I U k₀ φ κ a hφ halg ⊤ _ ((aux_sym_4070.mon k₀ ⊤).prod ℕ (aux_decl_303 n₀ n₁) _ fun w _ =>
    (aux_sym_4070.mat k₀ (Fin M) ⊤ _ (fun τ => (aux_sym_5600 Q (e w)).map τ.φ) _ (fun i j => (aux_sym_4070.alg k₀ ⊤).atom _ trivial)
      ((aux_sym_1771 k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, aux_sym_9054 _ _ k₀ F₀ aux_sym_7787 _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, eventually_eq_lem_30 sp hl hσ hX hQ,
    eventually_eq_lem_34 hσ hX Q, (eventually_all_finset (aux_decl_303 n₀ n₁)).mpr fun w _ => aux_eq_lem_617 hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ := h1 F hF
  refine ⟨m, m1, aux_sym_1112, fun v aux_sym_6589 hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have aux_sym_9569 (w : ℕ) (hw : w ∈ aux_decl_303 n₀ n₁) := aux_sym_6979 aux_sym_7787 (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := aux_le_lem_923 hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.aux_sym_3124.1.mono (aux_le_lem_923 hf.low.2.1 hf.low.2.2 hw).2) h3 (AuxNs146.aux_sym_208 (h2.basis w hw).1)
  simp only [h4] at aux_sym_9569
  have pos (w : ℕ) (hw : w ∈ aux_decl_303 n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((aux_sym_9569 w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ aux_decl_303 n₀ n₁) :=
    ((aux_sym_4070.aux_sym_6674 aux_sym_7787 (Fin M) _ ((aux_sym_5600 Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : auxDef_245 v ((aux_sym_5600 Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (aux_sym_9946 v aux_sym_6589)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := aux_sym_9569 w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (aux_sym_4070.aux_sym_3781 aux_sym_7787 (Fin M) _ v _ _ aux_sym_6589 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 aux_sym_6589 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
