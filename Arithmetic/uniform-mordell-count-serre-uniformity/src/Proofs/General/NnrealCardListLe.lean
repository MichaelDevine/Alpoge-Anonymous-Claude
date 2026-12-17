import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.Finset.FinsetCardListIff

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_le_lem_5951)

theorem sum_le_lem_390 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sum_le_lem_390 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem aux_lem_6878 : auxDef_7676 := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_step_40041 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_step_39428 : T.k ≤ K.Q := h.k.trans h_step_40041
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (aux_sym_5167.G.aux_sym_788 T.dep) ≤ Fintype.card T.ι * T.n :=
          AuxNs3967.card_le_lem_239 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum :=
          sum_le_lem_390 _ _ fun r _ => aux_le_lem_5951 _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := h_step_39428
  · have h_step_39066 := h.wf.rule r hr
    have hK := h_step_39066.2.1
    unfold aux_sym_5167.AuxNs441.K at hK
    rw [aux_sym_7815.aux_lem_4021] at hK
    have hc : (aux_sym_5167.AuxNs4792.c r.ω r.γ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k := ((aux_sym_7815.aux_iff_lem_1905 _ _).1 hK.1).1
    have hS : (aux_sym_5167.AuxNs4792.t r.z r.T r.θ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k := by
      have h1 := h_step_39066.1
      unfold aux_sym_5167.AuxNs441.S at h1
      exact (aux_sym_7815.aux_iff_lem_1905 _ _).1 h1
    simp only [aux_sym_5167.AuxNs4792.AuxNs149] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_step_12597 := h_step_39066.2.2 f hf
    have ht : (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ) : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k :=
      (AuxNs3967.aux_lem_28000 T h.wf r hr).2 f hf |>.2
    simp only [aux_sym_5167.AuxNs4792.AuxNs149] at ht
    have hN : 0 < s.N := s.aux_sym_2120
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_step_39428
      linarith [hS.2.1, ht.2.2]
    refine ⟨h_step_12597.1, mul_nonneg h_step_12597.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N h_step_12597.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end aux_sym_5167.E.AuxStruct286
