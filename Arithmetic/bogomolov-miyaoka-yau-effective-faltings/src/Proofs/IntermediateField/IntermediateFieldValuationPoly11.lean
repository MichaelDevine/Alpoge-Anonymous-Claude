import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_24916 : auxDef_1216 := by
  intro hC hK h_step_24630 hB L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ a ha
  have ch := h_step_24630 L Ω F b S V hb hV f hn.full
  obtain ⟨R, hR⟩ := ch.ring
  let M : Submonoid F :=
    { carrier := {s | s ∈ V.A Ω f ∧ V.ev β s = 1}
      mul_mem' h h' := ⟨hR.le (R.mul_mem (hR.ge h.1) (hR.ge h'.1)),
        by rw [ch.aux_sym_3137 β hβ _ h.1 _ h'.1, h.2, h'.2, one_mul]⟩
      one_mem' := ⟨hR.le R.one_mem, by simpa using ch.aux_sym_904 β 1 1 (by simp)⟩ }
  have kill : ∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → ¬V.aux_sym_995 b f β x → ∃ s ∈ M, x.aux_decl_218 1 s := fun x hx h => by
    obtain ⟨g, hg, h1⟩ : ∃ g ∈ V.A Ω f, 1 ≤ b (x.val g - algebraMap L Ω (V.ev β g)) := by
      by_contra hh
      push Not at hh
      exact h ⟨hβ, hx, hh⟩
    set c := x.val g - algebraMap L Ω (V.ev β g) with hc
    have c0 : c ≠ 0 := fun h0 => by simp [h0] at h1
    have ci := ch.const (-c⁻¹) (by rw [Valuation.map_neg, map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    have cm := ch.const _ (hb.aux_le_lem_15 (-V.ev β g))
    have m1 : g + aux_sym_2745 Ω (-V.ev β g) ∈ V.A Ω f := hR.le (R.add_mem (hR.ge hg) (hR.ge cm))
    have aux_sym_1112 := hR.le (R.mul_mem (hR.ge m1) (hR.ge ci))
    refine ⟨_, ⟨hR.le (R.add_mem R.one_mem (hR.ge aux_sym_1112)), ?_⟩, ?_⟩
    · rw [ch.aux_sym_3258 β hβ _ M.one_mem.1 _ aux_sym_1112, M.one_mem.2, ch.aux_sym_3137 β hβ _ m1 _ ci, ch.aux_sym_3258 β hβ _ hg _ cm,
        ch.aux_sym_904 β _ (-V.ev β g) (by simp), add_neg_cancel, zero_mul, add_zero]
    · have := x.aux_sym_1014 hC.aux_sym_7194 (x.alg_hom_lem_99 hC (hg.1 x hx)) (x.aux_sym_1816 hC.fld_124 (-c⁻¹))
      rw [add_zero] at this
      convert this using 1
      have e : algebraMap Ω F c * (algebraMap Ω F c)⁻¹ = 1 := mul_inv_cancel₀ (by simpa using c0)
      nth_rewrite 1 [hc] at e
      simp only [aux_sym_2745, map_neg, map_inv₀, map_sub] at e ⊢
      linear_combination -e
  choose! σ hσ hσ' using kill
  obtain ⟨s, hs, -, -, s1, s2, -⟩ := hB L Ω F b S V hb hV f β 0 hn hβ (Or.inl rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, V.v i (s ^ n * a) ≤ 1 := by
    have : ∀ i, ∃ n : ℕ, V.v i s ^ n * V.v i a ≤ 1 := fun i => by
      by_cases h : V.v i a ≤ 1
      · exact ⟨0, by simpa using h⟩
      · have h0 : 0 < V.v i a := zero_lt_one.trans (not_le.1 h)
        obtain ⟨n, h1⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0)
          (s2 i (by rintro rfl; exact h ha.2.1) (by rintro rfl; exact h ha.2.2))
        exact ⟨n, (mul_le_mul_left h1.le _).trans (inv_mul_cancel₀ h0.ne').le⟩
    choose n hn using this
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    rw [map_mul, map_pow]
    exact (mul_le_mul_left (pow_le_pow_of_le_one zero_le (hs.2 i) (Finset.le_sup (Finset.mem_univ i))) _).trans (hn i)
  have fin : {x : aux_sym_9762 Ω F | x.aux_decl_218 0 f ∧ ¬x.aux_decl_218 0 a}.Finite := by
    by_cases h0 : a = 0
    · simp [h0, aux_sym_9762.aux_decl_218]
    · exact (hC.fld_2726 Ω F a h0).subset fun x h h1 => h.2 (Or.inr h1.ge)
  have tm : ∀ T ⊆ fin.toFinset, ∏ x ∈ T, σ x ^ (-x.aux_sym_61 a).toNat ∈ M := fun T hT => M.prod_mem fun x hx =>
    M.pow_mem (hσ x (fin.mem_toFinset.1 (hT hx)).1 fun h => (fin.mem_toFinset.1 (hT hx)).2 (ha.1 x h)) _
  have aux_sym_10448 := M.pow_mem (x := s) ⟨hs, s1⟩ n
  have aux_sym_2578 := M.mul_mem (tm _ subset_rfl) aux_sym_10448
  refine ⟨_, aux_sym_2578.1, aux_sym_2578.2, fun x hx => ?_, fun i => mul_assoc _ _ a ▸ hV.aux_le_lem_6363 ((tm _ subset_rfl).1.2 i) (hn i)⟩
  by_cases h : x.aux_decl_218 0 a
  · simpa using x.aux_sym_1014 hC.aux_sym_7194 (aux_sym_2578.1.1 x hx) h
  · rw [← Finset.mul_prod_erase _ _ (fin.mem_toFinset.2 ⟨hx, h⟩)]
    refine x.aux_lem_27824 ?_ (x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1014 hC.aux_sym_7194
      (aux_lem_27939 hC x (hσ' x hx fun hh => h (ha.1 x hh)) _) ((tm _ (Finset.erase_subset _ _)).1.1 x hx)) (aux_sym_10448.1.1 x hx))
      (Or.inr le_rfl))
    omega

end aux_sym_5167.AuxNs6291.AuxNs6813
