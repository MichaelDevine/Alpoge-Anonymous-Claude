import Proofs.IntermediateField.IntermediateFieldMatrixFinrankEq2

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_1267 : auxDef_891 := by
  intro k l hF hM hP hG hL hE aux_sym_5952 hU hS h_step_9688 L Ω K _ _ _ _ _ t x ht hx B hB C₀ ι _ s₀ hs₀ a ha D hD
  have hC := k.aux_sym_5632
  obtain ⟨n, m, φ₀, hn, hm, hφ₀, hV⟩ := hU L Ω K t x ht hx D hD
  obtain ⟨-, aux_sym_4350, aux_sym_725⟩ := aux_sym_5952 Ω K x hx
  obtain ⟨C, j, -, hT, hj, -⟩ := aux_sym_725 C₀ C₀ (insert φ₀ (D.support.biUnion fun T => T.1))
  obtain ⟨φ, rfl⟩ := hT φ₀ (Finset.mem_insert_self _ _)
  have hφ := (map_ne_zero _).1 hφ₀
  choose s' a1 _ a3 aux_sym_6438 using fun T : D.support => C.lift T.1 fun a h =>
    hT a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨T.1, T.2, h⟩))
  obtain ⟨d, -, -, d2⟩ := hE L Ω _ t ht _ j C₀.y (aux_sym_4350 C₀).1
  have ha' : ∀ Q, a ≤ aux_decl_372 L (j ∘ s₀) t Q := fun Q => by
    obtain ⟨P, hP⟩ := (d2 ι s₀ hs₀).1 Q
    exact hP ▸ ha P
  have hs : j ∘ s₀ ≠ 0 := ne_zero_of_ring_hom_lem_4 (j : C₀.F →+* C.F) hs₀
  rw [show algebraMap C₀.F K ∘ s₀ = algebraMap C.F K ∘ (j ∘ s₀) from funext fun i => (hj _).symm]
  generalize j ∘ s₀ = s at hs ha'
  obtain ⟨Φ₀, c₀⟩ := aux_lem_18817 hs
  choose Φ' c' using fun T => aux_lem_18817 (a3 T)
  have c1 := c₀.mono (Finset.subset_union_left (s₂ := Finset.univ.biUnion Φ'))
  have c2 := fun T => (c' T).mono ((Finset.subset_biUnion_of_mem Φ' (Finset.mem_univ T)).trans
    (Finset.subset_union_right (s₁ := Φ₀)))
  obtain ⟨σ, hσ, hz⟩ := aux_sym_3478 hP hG ht c1 (aux_decl_448 Ω φ + ∑ T : D.support, m T • aux_sym_6598 Ω (s' T)).support
  obtain ⟨e1, e2⟩ := hM L Ω _ t ht ι s hs D.support _ s' (fun T => m T) φ σ _ _ (fun _ => 1) c1 c2 hσ hφ rfl
    (fun y => or_iff_not_imp_left.2 fun h => hz y (Finsupp.mem_support_iff.2 h))
    (fun b => ⟨one_ne_zero, fun V h e he => by
      obtain ⟨V', hV'⟩ := hL _ K (algebraMap C.F K) V
      have := hV V' ((l.under L Ω t ht K V').1.2 ⟨b, fun c hc => by
        rw [IsScalarTower.algebraMap_apply Ω C.F K, hV']
        exact h c hc⟩) (fun T => (e T).1) fun T => ⟨(e T).2, a1 T _ ▸ (map_ne_zero _).2 (he T).1, fun u hu => by
          have := (hV' _).2 ((he T).2 ⟨u, hu⟩)
          rwa [map_div₀, a1, a1] at this⟩
      rw [← hV']
      simpa [a1] using this⟩) (by simpa [aux_sym_1385] using (AuxNs860.aux_sym_256 (k.aux_sym_5298 ht)).1)
  simp only [map_one, aux_sym_1385, (AuxNs860.aux_sym_256 (k.aux_sym_5298 ht)).2, zero_mul, add_zero] at e2
  have aux_sym_7858 : ((aux_decl_448 Ω φ + ∑ T : D.support, m T • aux_sym_6598 Ω (s' T)).aux_sym_377 : ℝ) = ∑ T : D.support, m T * (aux_sym_6598 Ω (s' T)).aux_sym_377 := by
    rw [AuxNs84.aux_lem_25787, hC.fld_2902 Ω _ φ hφ, zero_add]
    induction (Finset.univ : Finset D.support) using Finset.induction_on with
    | empty => simp [AuxNs84.aux_sym_377]
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, Int.cast_add, ih,
        Int.cast_add]
  generalize aux_decl_448 Ω φ + ∑ T : D.support, m T • aux_sym_6598 Ω (s' T) = E at e1 e2 aux_sym_7858
  have aux_sym_755 : a * E.aux_sym_377 ≤ E.sum fun y i => i * aux_decl_372 L s t y := by
    rw [AuxNs84.aux_sym_377, Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (ha' y) (Int.cast_nonneg (e1 y)))
  have lin : ∀ N, n * B N D = ∑ T : D.support, m T * B N (Finsupp.single T.1 1) := fun N => by
    rw [Finset.sum_coe_sort D.support fun T => m T * B N (Finsupp.single T 1)]
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_one (D T), ← smul_eq_mul (D T), ← Finsupp.smul_single, map_smul, Rat.smul_def, ← mul_assoc]
    congr 1
    exact_mod_cast (hm T).symm
  have r1 : finrank Ω⟮C.y⟯ C.F * (n * B (aux_sym_347 K t) D) = E.aux_sym_377 := by
    rw [lin, aux_sym_7858, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← aux_sym_6438, h_step_9688 L Ω K t x ht hx B hB C _ _ (a3 T), Int.cast_mul]
  have r2 : finrank Ω⟮C.y⟯ C.F * (n * B (aux_sym_205 (algebraMap C.F K ∘ s)) D) = ∑ T : D.support, m T * aux_sym_373 L t (s' T) s σ := by
    rw [lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← aux_sym_6438, hS L Ω K t x ht hx B hB, hB.aux_sym_373 C c1 (c2 T) hσ]
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (aux_sym_4350 C).2)) (Nat.cast_pos.2 hn)
  rw [r2, mul_left_comm (n : ℝ), mul_left_comm, r1]
  exact aux_sym_755.trans e2

theorem aux_sym_10841 : auxDef_2450 := by
  intro k hF hN hP hG hV aux_sym_5952 hS h_step_9688 hK L Ω K _ _ _ _ _ t x ht hx B hB
  obtain ⟨⟨C₁⟩, aux_sym_4350, aux_sym_725⟩ := aux_sym_5952 Ω K x hx
  refine ⟨hS L Ω K t x ht hx B hB, fun T D hD => ?_, fun F _ _ _ _ _ y hy ι _ s hs => ?_⟩
  · obtain ⟨C, -, -, hT, -⟩ := aux_sym_725 C₁ C₁ T.1
    obtain ⟨s, -, -, a2, a3⟩ := C.lift T hT
    simpa [a3] using hK L Ω K t x ht hx B hB C _ s a2 0 (fun P => ((hF L Ω _ t ht _ s a2).1 P).2.2.2.2.2) D hD
  refine ⟨h_step_9688 L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs, fun κ _ s' hs' => ?_, hK L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs,
    fun hd => ?_⟩
  · obtain ⟨Φ, c1, c2⟩ := aux_exists_lem_14 hs hs'
    obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := hG L Ω F t ht ι s hs Φ ∅ c1
    refine ⟨Z, aux_sym_7014, fun l hl σ e => ?_⟩
    have hσ : aux_sym_8606 L t Φ s σ := e ▸ (aux_sym_619 l hl).1
    exact ⟨hσ.1, (aux_lem_4155 k hN ht hs hσ.1 hσ.2.1).1, hB.aux_sym_373 ⟨F, y, hy⟩ c1 c2 hσ⟩
  · obtain ⟨Φ, c1⟩ := aux_lem_18817 hs
    obtain ⟨σ, hσ, -⟩ := aux_sym_3478 hP hG ht c1 ∅
    obtain ⟨c, hc⟩ := hV L Ω F t ht ι s hs Φ σ c1 hσ hd
    exact ⟨c, fun n => ⟨hN L Ω F t ht ι s hs n, (hc n).trans_eq (by rw [← hB.aux_sym_373 ⟨F, y, hy⟩ c1 c1 hσ])⟩⟩

end aux_sym_5167.AuxNs6225.Inter
