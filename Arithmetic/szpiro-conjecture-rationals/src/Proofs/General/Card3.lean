import Proofs.ZMod.ZmodPrimeFinset

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_lem_1132 (hR : sumDef_99) (h_step_10213 : zmodPrimeDef_2) (aux_sym_5944 : zmodDef_215) (aux_sym_6200 : auxDef_10747) (hD : auxDef_1956)
    (h_step_15218 : primeDef_60) (h5 : listSumDef_11) (h_step_8167 : listSumDef_14) (hE : auxDef_7847) : auxDef_6964 := by
  intro F hF T s m hT hτ aux_sym_9143 hA hε hN hmN J aux_sym_5952 M hM h_step_19980
  have hH : AuxNs327 T s m := ⟨hT, hτ, aux_sym_9143, hA, hε, hN, hmN⟩
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) aux_sym_5952
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, h_step_31961⟩ := hF T s m hT hτ aux_sym_9143 hA hε hN hmN J aux_sym_5952 M hM h_step_19980
  have h_step_15765 : 0 < J := h_step_15218 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_31961 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, h_step_23599⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, fun y' hy' => ?_⟩
  have h0 := aux_sym_5944 T _ J q y e p y' hT hV hy'
  have hrd := h_step_10213 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_step_23599 y' hy')
  have aux_sym_4142 := hD T _ J q y e hT h_step_15765 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_step_39066 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_6200 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := h5 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, aux_sym_4352⟩ := hrd r hr
  have ht := h_step_8167 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 aux_sym_4352 h_step_39066
  have he := hE T.k m _ r.γ s.N hk aux_sym_9143 hmN aux_sym_9176 hC h_step_29846 h_step_20840
  exact ht.trans (add_le_add le_rfl he)

theorem aux_lem_21791 (h_step_55372 : auxDef_9755) (h1b : sumDef_194) (h_step_30231 : auxDef_8142) (h2b : auxDef_3281) (h_step_53852 : finsetDef_297) (h_step_38452 : evalDef_20)
    (h_step_1831 : evalDef_9) (h2f : evalDef_13) (h3a : optionEvalDef) (h_step_13057 : auxDef_6924) (h_step_45048 : auxDef_10557) (h_step_2250 : auxDef_13246) (h_step_40515 : auxDef_12724) (h_step_2337 : zmodPrimeEvalDef)
    (h_step_35621 : zmodDef_215) (h_step_20494 : auxDef_1864) (h_step_19117 : auxDef_7411) (h_step_33173 : auxDef_11796) (h_step_17925 : listSumDef_14) (h_step_42343 : auxDef_7847)
    (aux_sym_6200 : auxDef_10747) (hD : auxDef_1956) (h_step_15218 : primeDef_60) (h5 : listSumDef_11) : auxDef_6964 :=
  have h_step_9421 := h_step_13057 h3a
  have h_step_23767 := h_step_45048 h_step_9421 h_step_30231 h_step_53852 h2b h_step_55372 h1b aux_sym_6200
  have hPl := h_step_2250 h_step_9421 h_step_23767 h2b h_step_53852 h_step_55372 h1b aux_sym_6200 h2f
  have h_step_51250 := h_step_20494 h_step_55372 h2b h_step_53852 h1b aux_sym_6200
  aux_lem_1132 (h_step_40515 hPl h3a h2b h_step_53852 h_step_55372 h_step_38452 h_step_1831 h1b aux_sym_6200 h2f) (h_step_33173 h_step_2337 h_step_51250 h_step_19117) h_step_35621 aux_sym_6200 hD h_step_15218 h5 h_step_17925 h_step_42343

end aux_sym_5167.E.AuxNs3967
