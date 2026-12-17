module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem mvpoly_ideal_ne_zero_lem_3 (hC : idealListDef) (n : ℕ) (ρ : List AuxNs2550) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (aux_sym_5141 : List AuxNs2550),
      Ideal.ofList ((ρ ++ aux_sym_5141).map (AuxNs2550.aux_sym_131 n)) = J →
      ∃ l : List AuxNs2933,
        (∀ t < l.length, (l.getD t default).check n ρ
          (aux_sym_5141 ++ (l.map (AuxNs2933.auxDef_7038 n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ aux_sym_5141 ++ l.map (AuxNs2933.auxDef_7038 n)).map (AuxNs2550.aux_sym_131 n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro aux_sym_5141 aux_sym_5952
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ aux_sym_5141).map (AuxNs2550.aux_sym_131 n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ aux_sym_5141 fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (aux_sym_5141 ++ [s.auxDef_7038 n])).map (AuxNs2550.aux_sym_131 n)) := by
      rw [← aux_sym_5952]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (aux_sym_5141 ++ [s.auxDef_7038 n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem aux_lem_15748 : auxDef_1073 := by
  intro hS hN hC n ρ
  obtain ⟨aux_sym_1264, -, -, -, hconst, -, -, -, -, hsum, h_step_36384, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := mvpoly_ideal_ne_zero_lem_3 hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (AuxNs2933.auxDef_7038 n)) (C c) hmem
  have h_step_1900 : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have h_step_20847 : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (AuxNs2933.auxDef_7038 n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (AuxNs2933.auxDef_7038 n)) := by
    rw [← List.zip_append h_step_1900, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : AuxNs2550.auxDef_6451 n (AuxNs2550.add (AuxNs2550.aux_decl_468 ((cs.take ρ.length).zip ρ))
      (AuxNs2550.aux_decl_468 ((cs.drop ρ.length).zip (l.map (AuxNs2933.auxDef_7038 n)))))
      (AuxNs2550.const c) = true := by
    rw [h_step_36384, aux_sym_1264, hsum, hsum, hconst]
    exact hcs
  have aux_sym_3246 : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (AuxNs2933.auxDef_7038 n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [listDef_71, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, h_step_1900⟩, h_step_20847⟩, heq⟩, aux_sym_3246⟩

end aux_sym_5167.aux_sym_6953
