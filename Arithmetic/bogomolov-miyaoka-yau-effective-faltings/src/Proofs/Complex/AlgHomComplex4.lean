import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

theorem aux_lem_26983 : auxDef_6319 := by
  intro h_step_54047 h_step_30850 h_step_8850 h_step_35789 L K _ _ _ _ p m ω f hX aux_sym_8036 aux_sym_5417 hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have aux_sym_706 : f 0 ≠ 0 := by
    intro h
    apply aux_sym_8036
    simp [aux_sym_215, h]
  rcases m with _ | m
  · have h1 := h_step_30850 L K p ω (f (Fin.succ 0)) (aux_sym_5417 _)
    have h0 := h_step_30850 L K p ω (f 0) (aux_sym_5417 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (h_step_54047 L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        aux_sym_198 L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine h_step_8850 L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX aux_sym_706
        (fun O hO => ⟨aux_sym_5417 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ aux_sym_706]
      exact aux_sym_5417 i.succ O hO
    have hz := (h_step_35789 L K p t c y hX).2 _ hind hs
    apply aux_sym_8036
    simp only [aux_sym_215, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end aux_sym_5167.AuxNs4944
