import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_2236 : auxDef_7854 := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz h_step_20461 m1 aux_sym_1112 aux_sym_9946
  have aux_sym_6281 := k.aux_sym_5298 hb
  obtain ⟨⟨aux_sym_7933, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨aux_sym_6713, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, aux_sym_10146⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z aux_sym_6713 g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 aux_lem_23833 aux_sym_1112
  have d3 := dot _ _ _ 0 aux_sym_7933 l1 aux_lem_23833 aux_sym_9946
  rw [aux_sym_6281.fld_1035.aux_sym_256] at d2 d3
  have aux_sym_3640 : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → linearMapDef_14 L Ω B (aux_sym_205 s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [aux_sym_205, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.aux_sym_3640 _
  have h_step_8997 : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → linearMapDef_14 L Ω B (aux_sym_205 (algebraMap F K ∘ s)) := fun ι _ s hs =>
    aux_sym_3640 _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : linearMapDef_14 L Ω B (aux_sym_347 K t) := aux_sym_3640 _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have aux_sym_4686 : B (aux_sym_10316 K d) (aux_decl_230 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (h_step_8997 _ _ s0 _ h_step_20461)
  have lF : B (aux_sym_205 (algebraMap F K ∘ fun q : E.l => q.1)) (aux_decl_230 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (h_step_8997 _ _ aux_sym_7933 _ h_step_20461)
  have aux_sym_5389 : B (aux_sym_347 K t) (aux_decl_230 t K E d) = 0 := by
    have f1 := (hI.aux_sym_5632 F _ rfl _ _ s0).fibre
    have f2 := (hI.aux_sym_5632 F _ rfl _ _ aux_sym_6713).fibre
    rw [s1, AuxNs84.aux_lem_9692, k.aux_sym_5632.fld_1093] at f1
    rw [g1, AuxNs84.aux_lem_9692, k.aux_sym_5632.fld_1093] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [aux_decl_230, map_sub, map_add, mul_sub, mul_add, aux_sym_10146, aux_sym_10316, f1, f2]
    push_cast
    ring
  have aux_sym_5183 : B (aux_sym_9065 t K E) (aux_decl_230 t K E d) = 0 := by
    rw [aux_sym_9065, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, aux_sym_5389]
    simp
  have hχ : (0 : ℝ) < 2 * aux_sym_2928 Ω F - 2 := by
    have : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (aux_sym_10146 ▸ hχ), ?_, aux_sym_5389, ?_, aux_sym_5183, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (h_step_8997 _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, aux_sym_4686, aux_sym_5389]
    simp
  · have : B (aux_decl_230 t K E d) (aux_decl_230 t K E d) = -B (aux_decl_230 t K E d) (aux_sym_205 (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [aux_decl_230]
      rw [map_sub, map_add, hI.symm _ (aux_sym_10316 K d), hI.symm _ (aux_sym_9065 t K E), aux_sym_4686, aux_sym_5183]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end aux_sym_5167.AuxNs6225.AuxNs18
