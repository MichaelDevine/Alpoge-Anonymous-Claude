import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open V.aux_sym_956 AuxNs5782

theorem aux_sym_6293 : AuxNs2313 := by
  intro T hK hC α _ S hS aux_sym_3246
  obtain ⟨F, -, hF⟩ := hC (α × ℕ) S hS
  have hD : AuxNs344 fun (q : α × ℕ) (x : ℕ → ℂ) => ∀ c ∈ List.range (q.2 + 1), ¬S (q.1, c) x :=
    T.fld_2339.all (R := fun (r : (α × ℕ) × ℕ) x => ¬S (r.1.1, r.2) x)
      (T.fld_2339.comp (hC (α × ℕ) S hS) (f := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) (v := fun p => p.2)
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd) Computable.snd)
      (Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.snd))
  have hex : ∀ a, ∃ M : ℕ, ∀ x, ¬∀ c ∈ List.range (M + 1), ¬S (a, c) x := by
    intro a
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK (fun i => F (a, i)) fun M => by
      obtain ⟨x, hx⟩ := h M
      exact ⟨x, fun i hi => (hF (a, i) x).1 (hx i (List.mem_range.2 (Nat.lt_succ_of_le hi)))⟩
    obtain ⟨c, hc⟩ := aux_sym_3246 a x
    exact (hF (a, c) x).2 (hx c) hc
  obtain ⟨N, hN, h_step_38299⟩ := T.enum.fld_2807 (T.empty _ _ hD).1 hex
  refine ⟨N, hN, fun a x => ?_⟩
  have h1 : ¬∀ c ∈ List.range (N a + 1), ¬S (a, c) x := h_step_38299 a x
  push Not at h1
  obtain ⟨c, hc, hs⟩ := h1
  exact ⟨c, Nat.lt_succ_iff.1 (List.mem_range.1 hc), hs⟩

end aux_sym_5167.aux_sym_7037
