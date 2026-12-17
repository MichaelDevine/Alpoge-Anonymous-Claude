import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal Classical

theorem aux_lem_22341 : auxDef_1047 := by
  intro aux_sym_8686 r
  obtain ⟨κ, hκ, h⟩ := aux_sym_8686 r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C aux_sym_4167 l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.toAuxStruct5
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C aux_sym_4167 l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.aux_sym_10069 A hA _ (co.aux_mem_lem_30 hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.aux_sym_898 _ (co.aux_mem_lem_632 h1 n) _ h5 using 1; module⟩

end aux_sym_5167.AuxNs727.AuxNs266
