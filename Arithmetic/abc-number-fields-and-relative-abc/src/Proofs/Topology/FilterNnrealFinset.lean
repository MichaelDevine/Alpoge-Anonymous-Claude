import Proofs.Prime.PrimeLogFinsetLe14
import Proofs.Norm.ZmodPrimeNormLe3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

theorem aux_lem_24853 : primeNnrealFinsetDef_2 := by
  intro n σ _ _ α γ aux_sym_8036 a ha k p _ _ W η Λ 𝒥 l hK hη aux_sym_600 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, h_step_42243, parts⟩ := AuxNs4032.nnreal_finset_le_lem_8 aux_sym_8036 ha
  have dep : ∀ (l : Λ) m, aux_sym_5807 (fun j => AuxNs4032.aux_sym_10485 η Λ a (α, l, j)) (m + 1) ≤
      aux_sym_5807 (fun j => AuxNs4032.aux_sym_10485 η Λ a (γ, l, j)) m := fun l m => by
    rw [AuxNs4032.eq_of_nnreal_lem_215, AuxNs4032.eq_of_nnreal_lem_215]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, aux_sym_2084 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (AuxNs4032.aux_sym_215 E α γ (zmodDef_112 (N v))) (AuxNs4032.aux_sym_10485 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := AuxNs4032.zmod_eq_lem_255 (N v)
    simpa only [one_mul, AuxNs4032.aux_lem_6156] using AuxNs4032.eq_of_zmod_lem_375 hE aux_sym_8036 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := AuxNs4032.aux_lem_477 hs
  simp only [label]
  rw [AuxNs4032.aux_lem_6156, AuxNs4032.aux_lem_6156, AuxNs4032.eq_of_zmod_lem_375 hE aux_sym_8036 𝒥 hβ hχ dep,
      AuxNs4032.eq_of_nnreal_lem_128 𝒥 hE, h_step_42243,
    AuxNs4032.finset_eq_of_zmod_lem_5 hN fun t => 𝒥.comb (AuxNs4032.aux_sym_215 E α γ t) (AuxNs4032.aux_sym_10485 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := AuxNs4032.aux_lem_29263 𝒥 hE aux_sym_8036 hK hη aux_sym_600 hl (b := AuxNs4032.aux_sym_10485 η Λ b)
    (fun l m => by simp only [AuxNs4032.aux_sym_10411, AuxNs4032.eq_of_nnreal_lem_215, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (AuxNs4032.sum_le_of_zmod_finset_lem_12 (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    AuxNs4032.card_sum_le_of_nnreal_lem_2 𝒥 (AuxNs4032.aux_lem_14401 hE aux_sym_8036 t) hη aux_sym_600 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (AuxNs4032.aux_le_lem_9053 hη aux_sym_600)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := AuxNs4032.aux_le_lem_2929 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (AuxNs4032.card_le_lem_135 hη aux_sym_600 hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end aux_sym_5167.E.AuxNs1686
