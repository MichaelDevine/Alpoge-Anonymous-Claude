import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_9018 : auxDef_5055 := by
  intro h_step_49494 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch aux_sym_446 ρ e M H h_step_51502 hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (h_step_49494 L Ω K t x ht hx W G _ _).1 aux_sym_446.span hw
      have h1 := (aux_sym_446.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (aux_iff_lem_1130.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := aux_lem_7490 (M ⟨n, hn⟩) V
        obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := h_step_51502 V hV _ u hu
        rw [map_one, aux_eq_lem_4440, one_le_div₀ (aux_sym_9487 _ V), ← aux_iff_lem_112.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact iff_of_finset_lem_33.mp aux_sym_3055⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [aux_sym_9490] at hj
        · simp [aux_sym_2416 j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem aux_lem_3152 : auxDef_7430 := by
  intro h_step_46287 aux_sym_9179 h_step_43819 h_step_12883 h_step_49494 h_step_1264 h_step_8071 h_step_11635 h_step_5812 h_step_11312 h_step_32755 aux_sym_2643 h_step_49374 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS h_step_51502 hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, aux_sym_9157, aux_sym_3991⟩ := aux_sym_9179 L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := h_step_12883 ρ
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := h_step_1264 L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, aux_sym_446⟩ := h_step_8071 L Ω K t x ht hx B hB W G D (aux_sym_4725 (aux_sym_7635.mp hS))
  obtain ⟨s1, s2⟩ := h_step_5812 L Ω K t x ht hx B hB W G D c ch aux_sym_446 ρ o e M ho (aux_sym_7635.mp hS)
  rw [← s2, ← s1.right hB]
  refine h_step_46287 K W (AuxNs190 K) ⟨B, aux_sym_347 K t, H, aux_sym_7037 L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    h_step_43819 L Ω K t x ht hx B hB, aux_lem_29835, fun _ _ => aux_lem_10632, fun _ _ h => aux_lem_22417 h, fun E h => ⟨aux_sym_3991 E h, hH E h⟩,
    ⟨hp, (hH _ aux_sym_9157).trans_eq (hB.symm _ _)⟩, aux_sym_446.bot, fun A A' h hr => ?_,
    (h_step_11312 L Ω K t x ht hx B hB W G D c ch aux_sym_446).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    h_step_49374 L Ω K t x ht hx B hB W G D c ch aux_sym_446 hT, hPos L Ω K t x ht hx B hB W G D c ch aux_sym_446 ρ e' M' H h_step_51502 hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold aux_sym_332 at hr; linarith
      exact_mod_cast this
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => aux_sym_2416 ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr aux_sym_3055)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (h_step_49494 L Ω K t x ht hx W G A w).1 aux_sym_446.span aux_sym_2416
    obtain ⟨a1, a2⟩ := aux_sym_446.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_step_11635 L Ω K t x ht hx B hB W G D c ch aux_sym_446 A A' h
    have r1 : ∀ C, aux_sym_332 A (j C) = finrank K C := fun C => by rw [aux_sym_332, (a3 C).2.2]; push_cast; ring
    have r2 : aux_sym_332 A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := h_step_32755 L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_step_11635 L Ω K t x ht hx B hB W G D c ch aux_sym_446 ⊥ Q bot_le
    simp only [aux_sym_446.bot.1, aux_sym_446.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, aux_sym_8407, aux_sym_6691⟩ := aux_sym_2643 L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (aux_sym_8407 i)⟩, by simpa only [a2] using aux_sym_6691⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
