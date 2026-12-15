import Proofs.ArtinGalois.CoreArithmeticNs1992SchemesCurvesNs116

noncomputable section

namespace Arithmetic2.EffectiveForm

open V.SchemeSetting SearchHeights Encodable CoreArithmeticNs1992

theorem core_arithmetic_eq_lem_13672 : CoreArithmeticNs1992 := by
  intro T core_arithmetic_le_lem_1384 SL hK hC hS
  have h_eq_hyp_9522 : LinearRecurrenceNs10 fun (E : List SearchProcedure) u => IsLinearRecurrenceExistsPred2 E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨sumDef_212, -, h_closed_hyp_24⟩ := hC (List SearchProcedure) _ h_eq_hyp_9522
  have hex : ∀ E x, ∃ p : SearchProcedure, IsCoreArithmeticExistsPred212 (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := core_arithmetic_le_lem_1384.avoid ℕ x ∅ Set.countable_empty
    by_cases h : IsLinearRecurrenceExistsPred2 E (computable_eq_lem_6 t₁ x)
    · obtain ⟨p, hp, core_arithmetic_eq_lem_15176⟩ := matrix_linear_prop_of_matrix_lem T core_arithmetic_le_lem_1384 hK (sumDef_212 E) x t₁ ht₁ fun h' => (h_closed_hyp_24 E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => core_arithmetic_eq_lem_15176 t ((h_closed_hyp_24 E _).1 ht)⟩
    · obtain ⟨p, hp, core_arithmetic_eq_lem_15176⟩ := matrix_linear_prop_of_matrix_lem T core_arithmetic_le_lem_1384 hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl core_arithmetic_eq_lem_15176⟩
  have h_step_hyp_20084 : LinearRecurrenceNs10 fun (q : List SearchProcedure × ℕ) x => IsCoreArithmeticExistsPred212 (q.1, (decode₂ SearchProcedure q.2).getD []) x :=
    T.val_fld_5320.comp (core_arithmetic_eq_lem_4412 T hC) (f := fun q : List SearchProcedure × ℕ => (q.1, (decode₂ SearchProcedure q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List SearchProcedure × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, h_supp_mem_hyp_60⟩ := hS (List SearchProcedure) _ h_step_hyp_20084 fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show IsCoreArithmeticExistsPred212 (E, (decode₂ SearchProcedure (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, h_le_hyp_1668, hG⟩ := SL.prog (List SearchProcedure) ℕ N hN
  refine ⟨G, h_le_hyp_1668, fun E x => ?_⟩
  obtain ⟨c, hc, h_step_hyp_58940⟩ := h_supp_mem_hyp_60 E x
  have hg : IsCoreArithmeticExistsPred212 (E, (decode₂ SearchProcedure c).getD []) x := h_step_hyp_58940
  cases hd : decode₂ SearchProcedure c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [SearchProcedure.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : IsCoreArithmeticExistsPred212 (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end Arithmetic2.EffectiveForm
