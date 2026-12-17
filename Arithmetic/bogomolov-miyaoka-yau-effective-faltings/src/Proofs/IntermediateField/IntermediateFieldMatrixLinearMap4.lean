import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_392 : auxDef_6822 := by
  intro k aux_sym_3262 aux_sym_8265 hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z hI hn ε e M hε he hM
  have := hK.closed
  have aux_sym_6281 := k.aux_sym_5298 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.fld_761 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h ε e m M he hm hM
  have hf : linearMapDef_14 L Ω B (aux_sym_347 K t) := by
    rw [aux_sym_347, aux_sym_205, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.aux_sym_3640 _
  have top : ∀ N, B N (M (.last _) - D) = B N (aux_sym_9593 - aux_sym_4950) := fun N =>
    (aux_sym_3262.aux_sym_1626 L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (aux_sym_3262.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (aux_sym_8265 K V).1 (aux_sym_9593 - aux_sym_4950)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, linearMapDef_14 L Ω B N → aux_sym_302 (Ω := Ω) ν ε i * B N (aux_sym_347 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ aux_sym_302 (Ω := Ω) ν ε i * B N (aux_sym_347 K t) + B N aux_sym_4950 := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -aux_sym_6360 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (m b i i)) :=
      funext fun b => by simp [aux_eq_lem_503]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ aux_sym_6281.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, aux_sym_6281.fld_1035.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have aux_sym_4598 : ∀ i : Fin (r + 1), B (aux_sym_347 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.aux_sym_5926, hn.aux_sym_5389] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.aux_sym_5183, sub_zero], by rw [top, map_sub, hn.aux_sym_5389, sub_zero], fun i => ⟨?_, aux_sym_4598 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.fld_1249
    rw [hn.aux_sym_5183, hI.symm aux_sym_9593 (aux_sym_347 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(aux_sym_3262.aux_sym_1626 L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, aux_sym_4598, mul_zero]
  obtain ⟨n1, aux_sym_6544⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B aux_sym_9593 aux_sym_9593 + B aux_sym_4950 aux_sym_4950 := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.aux_sym_5183, hI.symm aux_sym_4950 aux_sym_9593]
    ring
  have t2 : B (M (.last _)) aux_sym_4950 = -B aux_sym_4950 aux_sym_4950 := by
    have := top aux_sym_4950
    rw [map_sub, map_sub, hI.symm aux_sym_4950 D, hI.symm aux_sym_4950 aux_sym_9593, hn.aux_sym_4686, hn.aux_sym_5183, hI.symm aux_sym_4950 (M _)] at this
    linarith
  have a2 := (two (.last r) _ aux_sym_6544).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.fld_2304).2
  have a3 := aux_sym_4598 (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.aux_sym_4686, ← sub_eq_zero.1 a3] at a0
  linarith [hn.aux_sym_9571]

end aux_sym_5167.AuxNs6225.AuxNs18
