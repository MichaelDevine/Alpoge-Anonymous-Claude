import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart5
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638SumLe740

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_19162 : IsPrimeSumNePred := by
  intro n σ _ _ α γ coeff_ne_zero_of_val_lem a ha k p _ _ W η Λ 𝒥 l hK hη val_fld_128 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, h_sum_hyp_258, parts⟩ := CombinatoricsGraphNs638.core_arithmetic_prop_of_sum_lem_94 coeff_ne_zero_of_val_lem ha
  have dep : ∀ (l : Λ) m, core_arithmetic_eq_of_matrix_lem_476 (fun j => CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a (α, l, j)) (m + 1) ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j => CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a (γ, l, j)) m := fun l m => by
    rw [CombinatoricsGraphNs638.convex_measure_eq_lem_3064, CombinatoricsGraphNs638.convex_measure_eq_lem_3064]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, absDef_114 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombinatoricsGraphNs638.poly_eq_lem_2 E α γ (zmodZmodDef_120 (N v))) (CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombinatoricsGraphNs638.zmod_ne_lem_94 (N v)
    simpa only [one_mul, CombinatoricsGraphNs638.convex_measure_eq_of_zmod_lem_128] using CombinatoricsGraphNs638.core_arithmetic_eq_of_zmod_lem_258 hE coeff_ne_zero_of_val_lem 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombinatoricsGraphNs638.convex_measure_prop_lem_20 hs
  simp only [label]
  rw [CombinatoricsGraphNs638.convex_measure_eq_of_zmod_lem_128, CombinatoricsGraphNs638.convex_measure_eq_of_zmod_lem_128, CombinatoricsGraphNs638.core_arithmetic_eq_of_zmod_lem_258 hE coeff_ne_zero_of_val_lem 𝒥 hβ hχ dep,
      CombinatoricsGraphNs638.sum_le_lem_372 𝒥 hE, h_sum_hyp_258,
    CombinatoricsGraphNs638.combinatorics_graph_eq_of_inj_zmod_lem hN fun t => 𝒥.comb (CombinatoricsGraphNs638.poly_eq_lem_2 E α γ t) (CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombinatoricsGraphNs638.combinatorics_graph_prop_of_card_sum_lem_4 𝒥 hE coeff_ne_zero_of_val_lem hK hη val_fld_128 hl (b := CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ b)
    (fun l m => by simp only [CombinatoricsGraphNs638.abelian_heights_eq_lem_3072, CombinatoricsGraphNs638.convex_measure_eq_lem_3064, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (CombinatoricsGraphNs638.sum_le_of_zmod_lem_52 (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombinatoricsGraphNs638.card_sum_le_lem_52 𝒥 (CombinatoricsGraphNs638.matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem t) hη val_fld_128 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombinatoricsGraphNs638.log_exp_le_lem_174 hη val_fld_128)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombinatoricsGraphNs638.combinatorics_graph_le_lem_848 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombinatoricsGraphNs638.card_le_lem_356 hη val_fld_128 hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end Arithmetic2.E.CombinatoricsGraphNs232
