import Proofs.Topology.ZmodPrimeFilter7

noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

theorem aux_lem_14321 (hE : logDef_133) (hL : logDef_129) (hA : logDef_62) : auxDef_414 := by
  intro A d c₀ M hc hM n J aux_sym_5952
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J aux_sym_5952
  have m1 : n ≤ aux_sym_5687 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have aux_sym_1112 : 10 ≤ aux_sym_5687 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have aux_sym_9946 : M ≤ aux_sym_5687 M n := le_max_right _ _
  have aux_sym_3185 : (2 : ℝ) ≤ (aux_sym_5687 M n : ℝ) := by exact_mod_cast (show 2 ≤ aux_sym_5687 M n by omega)
  have aux_sym_8362 : c₀ ≤ (aux_sym_5687 M n : ℝ) := hM.trans (by exact_mod_cast aux_sym_9946)
  have lifts := hL d c₀ hc n 10 (aux_sym_5687 M n) (aux_sym_2422 M n) (aux_sym_3954 n) 2 J le_rfl m1 aux_sym_1112 aux_sym_3185 aux_sym_8362 le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (aux_sym_2422 M n) (aux_sym_4221 M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show aux_sym_8380 ≤ Real.log W.J
  rw [hW]
  exact h0

theorem aux_lem_8823 (h : auxDef_11232) (i : auxDef_2666) (ii : auxDef_6594) (h_step_9207 : auxDef_5224) (aux_sym_1850 : zmodDistNnrealDef_6) (k : auxDef_5859)
    (w : auxDef_7846) (l : finsetDef_195) (c : primeNnrealFinsetDef_2) : finsetCardDef_32 :=
  h (i w) (ii l) (h_step_9207 c) aux_sym_1850 k

theorem aux_lem_24788 (aux_sym_8407 : auxDef_5088) (aux_sym_6691 : auxDef_8806) (aux_sym_5404 : auxDef_6771) (aux_sym_9087 : auxDef_7341) (aux_sym_7089 : auxDef_11870) (aux_sym_4226 : auxDef_3212) (aux_sym_3940 : finsetCardSumDef_5)
    (m1 : auxDef_10166) (aux_sym_1112 : auxDef_6740) (aux_sym_9946 : finsetCardDef_8) (aux_sym_3185 : cardDef_134) (aux_sym_8362 : auxDef_5340) (aux_sym_4723 : logFinsetSumDef_9)
    (aux_sym_6905 : zmodExpDef) (aux_sym_3055 : logDef_133) (aux_sym_2416 : logDef_129) (aux_sym_9490 : logDef_62) (aux_sym_7933 : auxDef_11232) (l1 : finsetDef_195)
    (aux_sym_1247 : primeNnrealFinsetDef_2) (aux_sym_2187 : auxDef_7846) (aux_sym_3490 : auxDef_5859) (e1 : auxDef_2666) (e2 : auxDef_6594) (aux_sym_7858 : auxDef_5224) (aux_sym_755 : zmodDistNnrealDef_6)
    (aux_sym_1793 : auxDef_6156) : auxDef_8241 :=
  ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_lem_14321 aux_sym_3055 aux_sym_2416 aux_sym_9490, aux_lem_8823 aux_sym_7933 e1 e2 aux_sym_7858 aux_sym_755 aux_sym_3490 aux_sym_2187 l1 aux_sym_1247, aux_sym_1793⟩

end aux_sym_5167.E
