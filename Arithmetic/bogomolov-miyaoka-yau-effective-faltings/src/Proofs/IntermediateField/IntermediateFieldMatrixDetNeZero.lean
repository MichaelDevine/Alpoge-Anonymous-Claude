import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule13

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem aux_sym_10857 (o : AuxStruct3) (hN : matrixFinsetDef_14) : nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 => ∀ B z G' D',
    AlgHomFinsuppStruct L t x B → AuxNs2514 L t B (D' + aux_sym_4950) aux_sym_9593 aux_sym_4950 z → linearMapDef_14 L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    matrixDef_333 ε e → AuxNs1675 L Ω G e M → B aux_sym_9593 (M (.last _) - D) = B aux_sym_9593 aux_sym_9593 ∧
      B (aux_sym_347 K t) (M (.last _) - D) = B (aux_sym_347 K t) aux_sym_9593 ∧ (∀ i : Fin (r + 1),
        B aux_sym_9593 (M i.castSucc - D) = aux_sym_302 (Ω := Ω) ν ε i * B (aux_sym_347 K t) aux_sym_9593 ∧ B (aux_sym_347 K t) (M i.castSucc - D) = 0) ∧
      ∀ a, AuxNs1889 ν P a ε → (∀ b : aux_sym_3292 L t, b.1 a = 1 → ∀ V, AuxNs1608 b.1 V → AuxStruct27 aux_sym_4950 V 1) →
        B aux_sym_9593 aux_sym_9593 - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, aux_sym_3262, aux_sym_8265, hT, hB, hG⟩ : AuxStruct41 ∧ AuxStruct222 ∧ auxDef_10629 ∧ AuxNs2090 ∧ AuxNs3953 ∧ AuxNs2071 :=
    ⟨o.k, o.aux_sym_3262, o.gen, o.aux_sym_9805, o.fld_899, o.fld_57⟩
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
  have aux_sym_6544 := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B aux_sym_9593 aux_sym_9593 + B aux_sym_4950 aux_sym_4950 := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.aux_sym_5183, hI.symm aux_sym_4950 aux_sym_9593]
    ring
  have t2 := hn.aux_sym_4686
  have a2 := (two (.last r) _ aux_sym_6544).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (aux_sym_347 K t), aux_sym_4598, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.aux_sym_9571]

theorem aux_sym_10187 : AuxNs6505 := by
  intro o aux_sym_3644 aux_sym_3 hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : AuxNs2090 ∧ AuxNs3500 ∧ AuxNs4436 ∧ AuxNs1487 := ⟨o.aux_sym_9805, o.aux_sym_2811, o.thin, o.flag⟩
  have hS := aux_sym_10857 o hS L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.fld_761 ha0
  obtain ⟨aux_sym_2720, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', aux_sym_7719⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := aux_sym_3644 L Ω K t x hb hK _ _ G e aux_sym_2720
  obtain ⟨M', hM'⟩ := aux_sym_3644 L Ω K t x hb hK _ _ G e' aux_sym_2720
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := hS ε e M hε he hM
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := hS 1 e' M' (by simp) aux_sym_7719 hM'
  have s1 := (hT L Ω t hb _ ν h.fld_761 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.fld_761 1 (by simp)).2.1
  set δ := aux_sym_2348 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : linearMapDef_14 L Ω B (aux_sym_347 K t) := of_linear_map_lem hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have aux_sym_2217 := hn.aux_sym_2217
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have aux_sym_2439 : (0 : ℝ) < q := hδ.trans_lt aux_sym_1386
  have ev : ∀ N, B (aux_sym_9593 + q • aux_sym_347 K t) N = B aux_sym_9593 N + q * B (aux_sym_347 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (aux_sym_9593 + q • aux_sym_347 K t) (aux_sym_9593 + q • aux_sym_347 K t) = B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593 := by
    rw [ev, hI.symm aux_sym_9593, hI.symm (aux_sym_347 K t) (_ + _), ev, ev, hn.aux_sym_5926, hI.symm aux_sym_9593 (aux_sym_347 K t)]
    ring
  have Hc : B (aux_sym_9593 + q • aux_sym_347 K t) (∑ i, (M i - D)) = B aux_sym_9593 aux_sym_9593 + (q + δ) * B (aux_sym_347 K t) aux_sym_9593 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (aux_sym_838 i).1, (aux_sym_838 i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593 := by positivity
  have key := aux_sym_3 L Ω K t x hb hK B hI _ _ G e e' M M' D (aux_sym_9593 + q • aux_sym_347 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h)
  · rw [HH, Hc] at key
    have aux_sym_5336 : (B aux_sym_9593 aux_sym_9593 + (q + δ) * B (aux_sym_347 K t) aux_sym_9593) ^ 2 ≤ (B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have aux_sym_5555 := aux_sym_2364 a hg ha
    have aux_sym_3657 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have aux_sym_9236 := mul_lt_mul_of_pos_right aux_sym_5010 fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at aux_sym_9236
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [aux_sym_1323, aux_sym_1492]
      positivity
    · rw [(aux_sym_4257 i).1, (aux_sym_4257 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.fld_1249 N hN') (mul_nonneg aux_sym_2439.le (hf N hN'))

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
