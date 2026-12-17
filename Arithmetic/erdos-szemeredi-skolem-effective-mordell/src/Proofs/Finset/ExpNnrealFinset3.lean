import Proofs.Finset.NnrealFinsetEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

theorem card_of_exp_lem (h_step_1034 : expDef_18) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → auxDef_263) (z : σ → ℝ) (π ε : ℝ) (hs : AuxNs163 top bot) (aux_sym_5944 : AuxNs6477 Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    AuxNs6477 (aux_sym_387 (aux_sym_7135 top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      AuxNs6477 (aux_sym_387 (aux_sym_7135 top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [aux_eq_lem_9617 top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact aux_sym_5944
    · intro b s hb ih
      rw [mem_of_finset_lem_44 top bot hs c Z hb, Finset.sum_insert hb]
      have h := h_step_1034 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [finset_eq_lem_85, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem aux_lem_6742 : auxDef_867 := by
  intro aux_sym_8572 A d n K hK σ _ _ B _ top bot c Z z hs hcard aux_sym_5944 h_step_41736
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_1034, h_step_54861⟩ := aux_sym_8572.var
  have he : 0 < Real.exp (-K.aux_sym_10236) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.aux_sym_10236) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.aux_sym_10236) * Real.exp (-K.aux_sym_10236 - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.aux_sym_10236 - z (top β)) = Real.exp (-K.aux_sym_10236) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.aux_sym_10236) * Real.exp (-K.aux_sym_10236 - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.aux_sym_10236 - z (top β))) := by gcongr; exact h_step_41736 β
      _ = 2 * Real.exp (-K.aux_sym_10236) := by rw [e2]
  obtain ⟨g, hg⟩ := h_step_54861 Z _ z 0 _ aux_sym_5944 (card_of_exp_lem h_step_1034 top bot c Z z 0 _ hs aux_sym_5944 hc)
  refine ⟨g, ?_⟩
  unfold aux_sym_10349 at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have h_step_40367 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.aux_le_lem_2126 (by norm_num)
  rw [pow_one] at h_step_40367
  have hp := hK.aux_sym_10912.2.1
  have hQ := hK.aux_lt_lem_1298
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.aux_sym_10236)) ≤ K.Q * (2 * Real.exp (-K.aux_sym_10236)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h_step_40367 he.le]

end aux_sym_5167.E.AuxStruct286
