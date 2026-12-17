module

public import Proofs.Galois.GaloisNumberFieldIdealMem4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L}

theorem aux_mem_lem_1446 : (AuxNs423.o : (h.aux_sym_7739 p).T.toAuxStruct262.X) ∈ auxDef_11215 (h.aux_sym_7739 p) := by
  refine ⟨(h.aux_sym_7739 p).aux_sym_195.aux_eq_zero_lem_1065, (AuxNs423.o : (h.aux_sym_7739 p).T.toAuxStruct262.X).pt.2, 0, ?_⟩
  have e : (AuxNs423.o : (h.aux_sym_7739 p).T.toAuxStruct262.X).pt.1 = (h.aux_sym_7739 p).T.o := by
    show (h.aux_sym_7739 p).T.toAuxStruct262.o.pow Unit = (h.aux_sym_7739 p).T.o
    exact aux_sym_223.aux_eq_lem_16223 _
  have hm : (h.aux_sym_7739 p).T.o ∈ (h.aux_sym_7739 p).T.L Unit := e ▸ (AuxNs423.o : (h.aux_sym_7739 p).T.toAuxStruct262.X).pt.2
  have hz := aux_sym_223.aux_eq_lem_845 ((h.aux_sym_7739 p).T.fld_1412 _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem AuxNs343.le_of_finset_lem_18 {aux_sym_7570 : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (h_step_12497 : ∀ z ∈ aux_sym_7570, auxDef_1821 z ∧ auxDef_9217 z ∧ aux_sym_2804 z ≤ r' ∧ ∃ I : Finset aux_sym_247, AuxNs3832 I ∧ AuxNs6681 I z)
    {k : ℕ} {Λ : (h.aux_sym_7739 p).T.toAuxStruct262.X}
    (hΛ : Λ ∈ (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_427 aux_sym_7570 AuxNs423.o k) :
    ∃ s : AuxNs343 h p, s.aux_sym_283 = Λ ∧ s.aux_sym_9445.length ≤ k ∧ s.aux_sym_272 ≤ k * r' ∧ ∀ z ∈ s.aux_sym_9445, z ∈ aux_sym_7570 := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = AuxNs423.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [AuxNs343.aux_sym_272], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, h_step_54295⟩ := h_step_12497 z hz
      refine ⟨⟨s.aux_sym_9445 ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.aux_sym_2999 w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.aux_sym_3399 w hw
        · rw [List.mem_singleton.1 hw]
          exact h_step_54295
      · show (s.aux_sym_9445 ++ [z]).foldl (aux_sym_7026 (h.aux_sym_7739 p)) AuxNs423.o = aux_sym_7026 (h.aux_sym_7739 p) (s.aux_sym_9445.foldl (aux_sym_7026 (h.aux_sym_7739 p)) AuxNs423.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.aux_sym_9445 ++ [z]).map aux_sym_2804).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h_step_54981 : (s.aux_sym_9445.map aux_sym_2804).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end aux_sym_10207.AuxNs1824
