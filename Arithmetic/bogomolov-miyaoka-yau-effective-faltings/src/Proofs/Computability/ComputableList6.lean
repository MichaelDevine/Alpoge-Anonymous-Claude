import Proofs.IntermediateField.IntermediateFieldMvpolyComplex6

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open V.aux_sym_956 AuxNs5782 Encodable AuxNs3396

theorem aux_sym_5978 : AuxNs3396 := by
  intro T aux_sym_2321 SL hK hC hS
  have h_step_54327 : AuxNs344 fun (E : List AuxNs44) u => auxDef_258 E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨aux_sym_3322, -, h_step_7328⟩ := hC (List AuxNs44) _ h_step_54327
  have hex : ∀ E x, ∃ p : AuxNs44, complexListDef_4 (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := aux_sym_2321.avoid ℕ x ∅ Set.countable_empty
    by_cases h : auxDef_258 E (aux_decl_83 t₁ x)
    · obtain ⟨p, hp, aux_sym_6589⟩ := aux_sym_216 T aux_sym_2321 hK (aux_sym_3322 E) x t₁ ht₁ fun h' => (h_step_7328 E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => aux_sym_6589 t ((h_step_7328 E _).1 ht)⟩
    · obtain ⟨p, hp, aux_sym_6589⟩ := aux_sym_216 T aux_sym_2321 hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl aux_sym_6589⟩
  have h_step_17771 : AuxNs344 fun (q : List AuxNs44 × ℕ) x => complexListDef_4 (q.1, (decode₂ AuxNs44 q.2).getD []) x :=
    T.fld_2339.comp (list_lem_4 T hC) (f := fun q : List AuxNs44 × ℕ => (q.1, (decode₂ AuxNs44 q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List AuxNs44 × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, h_step_38299⟩ := hS (List AuxNs44) _ h_step_17771 fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show complexListDef_4 (E, (decode₂ AuxNs44 (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, h_step_6257, hG⟩ := SL.prog (List AuxNs44) ℕ N hN
  refine ⟨G, h_step_6257, fun E x => ?_⟩
  obtain ⟨c, hc, h_step_52168⟩ := h_step_38299 E x
  have hg : complexListDef_4 (E, (decode₂ AuxNs44 c).getD []) x := h_step_52168
  cases hd : decode₂ AuxNs44 c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [AuxNs44.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : complexListDef_4 (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end aux_sym_5167.aux_sym_7037
