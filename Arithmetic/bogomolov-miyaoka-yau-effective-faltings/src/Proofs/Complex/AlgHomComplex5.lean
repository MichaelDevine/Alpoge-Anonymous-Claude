import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

theorem aux_lem_20035 : auxDef_880 := by
  intro aux_sym_1781 wedge decompose L K _ _ _ _ p m ω f hX hind aux_sym_5417
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨aux_sym_8036, g, hg, hgi⟩ := hind
  have hT : (PiTensorProduct.tprod K fun _ : Fin m => ω : V.aux_sym_956.PluriFormInternal L K p m) ≠ 0 ∧
      f 0 ≠ 0 := by
    have h0 := aux_sym_8036
    simp only [aux_sym_215] at h0
    exact ⟨right_ne_zero_of_smul h0, left_ne_zero_of_smul h0⟩
  have hgf : ∀ i, f i.succ = g i * f 0 := by
    intro i
    have h := hgi i
    simp only [aux_sym_215] at h
    rw [smul_smul] at h
    exact smul_left_injective K hT.1 h
  have hs : (fun i => f i.succ / f 0) = g := funext fun i => by
    rw [hgf, mul_div_cancel_right₀ (g i) hT.2]
  obtain ⟨t, c, y, rfl⟩ := (aux_sym_1781 L K p).1 ω
  have hw : ∀ i, aux_sym_198 L c (fun a => (Fin.cons (g i) (y a) : Fin (p + 1) → K)) = 0 := fun i =>
    wedge L K p m t c y (f 0) (g i) hX hT.2 fun O hO =>
      ⟨aux_sym_5417 0 O hO, by rw [← hgf]; exact aux_sym_5417 i.succ O hO⟩
  obtain ⟨a, ha⟩ := (decompose L K p t c y hX).1 g hg hw
  exact ⟨a, by rw [hs]; exact ha⟩

end aux_sym_5167.AuxNs4944
