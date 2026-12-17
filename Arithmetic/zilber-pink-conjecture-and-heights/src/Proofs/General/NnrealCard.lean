import Proofs.General.LogNnrealCardDefs
import Proofs.ZMod.ZmodPrimeFinset
import Proofs.General.AuxEqLemmas7
import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Topology.ZmodTendstoEventuallyEq2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_12498 (h_step_51866 : nnrealDef_206) (ref : nnrealDef_192) (good : AuxNs1157) (aux_sym_5846 : AuxNs6711) (top : AuxNs4787)
    (aux_sym_5421 : nnrealDef_116) (small : nnrealDef_189) (aux_sym_7026 : nnrealDef_69) (aux_sym_4519 : distLogNnrealDef_7) (aux_sym_8187 : logNnrealDef_9) :
    nnrealListDef_2 := by
  intro A d n ι _ _ K dep τ hK sh aux_sym_9663 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, aux_sym_7175, clean⟩ := good K dep τ hK sh R aux_sym_9663 M hc hM hM'
  obtain ⟨aux_sym_4537, mv, aux_sym_3119, off⟩ := aux_sym_8187 K dep τ hK.num sh R q m hq
  have r := h_step_51866 K dep τ hK.num sh
  have aux_sym_10411 : ∀ β, (aux_decl_53 K dep ∘ aux_sym_363 K dep τ) (β, true) + K.aux_sym_10236 ≤ (aux_decl_53 K dep ∘ aux_sym_363 K dep τ) (β, false) := fun β => by
    have e := r.fld_2521 β _ (r.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
    have aux_sym_5952 : 0 ≤ K.J := le_trans (by positivity) hK.num.aux_sym_1946
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * K.L := by unfold aux_sym_190.L; positivity
    change K.aux_sym_10236 + K.aux_sym_10236 ≤ aux_decl_53 K dep (aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)))
    linarith [hK.num.aux_sym_9445.2.2.2.1]
  refine ⟨⟨q, R.aux_sym_283 q m, R.F, aux_decl_53 K dep ∘ aux_sym_363 K dep τ, fun l => m * aux_sym_74 K τ l, mv, hq.mem,
    ((A.pl q).dist_nnreal_eq_zero_lem _ 0).2.1, R.fld_1525, fun α => r.size _, aux_sym_10411, aux_sym_4537, aux_sym_3119, fun z hz => (off z hz).2,
    (aux_sym_5846 K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, aux_sym_5421 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, aux_sym_7175, fun ω hω hτ => ⟨R.aux_sym_8456 q m ω, ((A.pl q).dist_nnreal_eq_zero_lem _ 0).2.1,
    aux_sym_7026 K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      aux_sym_4519 K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem aux_lem_11186 (aux_sym_8572 : AuxStruct244) (st : AuxNs5867) {A : aux_sym_279} {d : AuxNs273 A} {T : AuxNs4834} {S : AuxNs1460 d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : AuxNs4096.AuxStruct286} (pre : AuxStruct28 S b C J t (100 * m ^ 3)) (hyp : AuxNs3967.AuxNs327 T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : AuxNs3967.zmodPrimeDef_9 T s m Q' J := by
  have aux_sym_9129 : expDef_54 := st.aux_sym_9129 aux_sym_8572
  have aux_sym_8513 : auxDef_7559 := st.aux_sym_8513 aux_sym_8572 aux_sym_9129
  have aux_sym_7212 : auxDef_3154 := st.aux_sym_7212 aux_sym_8572 aux_sym_9129 aux_sym_8513
  have aux_sym_7562 : auxDef_2933 := st.aux_sym_7562 aux_sym_8572 aux_sym_9129 aux_sym_8513
  have aux_sym_7178 : auxDef_3544 := st.aux_sym_7178 aux_sym_8572 aux_sym_9129 aux_sym_8513
  have aux_sym_2777 : AuxNs2823 := st.aux_sym_2777 aux_sym_8572
  have aux_sym_9045 : AuxNs5326 := st.aux_sym_9045 aux_sym_8572 aux_sym_2777
  have aux_sym_7849 : cardDef_74 := st.aux_sym_7849 aux_sym_8572
  have aux_sym_4745 : distNnrealDef := st.aux_sym_4745 aux_sym_8572 aux_sym_2777
  have aux_sym_5115 : expCardDef_2 := st.aux_sym_5115 aux_sym_8572
  have aux_sym_7700 : nnrealDef_135 := st.aux_sym_7700 aux_sym_8572
  have aux_sym_3173 : nnrealDef_96 := st.aux_sym_3173 aux_sym_8572 aux_sym_7700
  have aux_sym_4086 : distDef_3 := st.aux_sym_4086 aux_sym_8572
  have aux_sym_9680 : AuxNs3586 := st.aux_sym_9680 aux_sym_8572 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have upperBound : auxDef_158 := st.upperBound aux_sym_8572
  have aux_sym_2436 : auxDef_855 := st.aux_sym_2436 aux_sym_8572
  have aux_sym_9492 : nnrealDef_206 := st.aux_sym_9492 aux_sym_8572
  have aux_sym_5788 : AuxNs1140 := st.aux_sym_5788 aux_sym_8572 aux_sym_9492
  have aux_sym_5956 : nnrealDef_226 := st.aux_sym_5956 aux_sym_8572 aux_sym_9492
  have aux_sym_3845 : nnrealDef_36 := st.aux_sym_3845 aux_sym_8572 aux_sym_9492 aux_sym_5956
  have aux_sym_10148 : nnrealDef_192 := st.aux_sym_10148 aux_sym_8572 aux_sym_9492 aux_sym_9045
  have aux_sym_7529 : AuxNs1157 := st.aux_sym_7529 aux_sym_8572 aux_sym_9492 aux_sym_2777 aux_sym_9680
  have aux_sym_6576 : AuxNs719 := st.aux_sym_6576 aux_sym_8572 aux_sym_9492 aux_sym_4086
  have aux_sym_7707 : AuxNs6711 := st.aux_sym_7707 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_4086 aux_sym_6576
  have aux_sym_2413 : AuxNs4398 := st.aux_sym_2413 aux_sym_8572 aux_sym_9492 aux_sym_5788 aux_sym_7849
  have aux_sym_7979 : AuxNs6804 := st.aux_sym_7979 aux_sym_8572 aux_sym_7707
  have aux_sym_7094 : AuxNs4787 := st.aux_sym_7094 aux_sym_8572 aux_sym_2777 aux_sym_7707 aux_sym_2413 aux_sym_7979
  have aux_sym_10318 : nnrealDef_116 := st.aux_sym_10318 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_3845 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_4561 : nnrealDef_189 := st.aux_sym_4561 aux_sym_8572 aux_sym_9492 aux_sym_5788 aux_sym_5115 aux_sym_7707
  have aux_sym_2911 : nnrealDef_69 := st.aux_sym_2911 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_6633 : distLogNnrealDef_7 := st.aux_sym_6633 aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_7700
  have aux_sym_5090 : logNnrealDef_9 := st.aux_sym_5090 aux_sym_8572 aux_sym_9492 aux_sym_5788 aux_sym_5115
  have aux_sym_5564 : auxDef_5941 := st.aux_sym_5564 aux_sym_8572
  have aux_sym_7282 : AuxNs1627 := st.aux_sym_7282 aux_sym_8572
  have aux_sym_2278 : nnrealEvalDef_3 := st.aux_sym_2278 aux_sym_8572 aux_sym_7282
  have aux_sym_4060 : nnrealDef_113 := st.aux_sym_4060 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_2777 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_2440 : nnrealDef_137 := st.aux_sym_2440 aux_sym_8572 aux_sym_2777 aux_sym_9045
  have aux_sym_1055 : nnrealDef_44 := st.aux_sym_1055 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_2777 aux_sym_2440
  have aux_sym_7680 : nnrealDef_225 := st.aux_sym_7680 aux_sym_8572 aux_sym_5956 aux_sym_2777 aux_sym_7282
  have aux_sym_3288 : nnrealDef_203 := st.aux_sym_3288 aux_sym_8572
  have aux_sym_9546 : AuxNs6771 := st.aux_sym_9546 aux_sym_8572 aux_sym_9492 aux_sym_7849 aux_sym_3288
  have aux_sym_8871 : nnrealDef_142 := st.aux_sym_8871 aux_sym_8572 aux_sym_9045 aux_sym_3173 aux_sym_7680 aux_sym_3288
  have aux_sym_10065 : AuxNs4399 := st.aux_sym_10065 aux_sym_8572 aux_sym_2278 aux_sym_9546 aux_sym_8871
  have aux_sym_1044 : nnrealEvalDef := st.aux_sym_1044 aux_sym_8572 aux_sym_2777 aux_sym_9045 aux_sym_10065 upperBound
  have corner : auxDef_98 := st.corner aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_3586 : AuxNs1772 := st.aux_sym_3586 aux_sym_8572 aux_sym_2777 aux_sym_5564 aux_sym_10065
  have aux_sym_8444 : nnrealDef_197 := st.aux_sym_8444 aux_sym_8572 aux_sym_9546 aux_sym_8871
  have congruence : AuxNs248 := st.congruence aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_2777 aux_sym_9045 aux_sym_3173 aux_sym_4060 aux_sym_7680 aux_sym_9546 aux_sym_8871
  have liouville : Liouville := st.liouville aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_3173 aux_sym_7849 aux_sym_4745 aux_sym_2436 aux_sym_10065 aux_sym_1044 corner
  have reduction : AuxNs353 := st.reduction aux_sym_8572 aux_sym_9492 aux_sym_7849 aux_sym_9546 aux_sym_8871
  have aux_sym_10706 : AuxNs4679 := st.aux_sym_10706 aux_sym_8572
  have aux_sym_7772 : AuxNs1229 := st.aux_sym_7772 aux_sym_8572
  have aux_sym_5710 : AuxNs3569 := st.aux_sym_5710 aux_sym_8572 aux_sym_10706 aux_sym_7772
  have h_step_33526 : nnrealListDef_2 := aux_lem_12498 aux_sym_9492 aux_sym_10148 aux_sym_7529 aux_sym_7707 aux_sym_7094 aux_sym_10318
    aux_sym_4561 aux_sym_2911 aux_sym_6633 aux_sym_5090
  have aux_sym_3148 : AuxNs2908 := st.aux_sym_3148 aux_sym_8572 aux_sym_10706 aux_sym_7772 aux_sym_7282 h_step_33526 aux_sym_1055 aux_sym_3586 aux_sym_8444 congruence liouville reduction aux_sym_5710
  exact aux_sym_3148 T (auxDef_14240 S b J t (100 * m ^ 3)) s m Q' ⟨aux_sym_8513 _ _ _ _ _ _ pre, aux_sym_7212 _ _ _ _ _ _ pre,
    aux_sym_7562 _ _ _ _ _ _ pre, aux_sym_7178 _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem aux_le_lem_8539 {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m : ℕ} (hyp : AuxNs3967.AuxNs327 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have aux_sym_9946 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem aux_lem_20421 (model : auxDef_520) (aux_sym_8572 : AuxStruct244) (st : AuxNs5867) : AuxNs3967.auxDef_6931 aux_decl_982 := by
  obtain ⟨aux_sym_1403⟩ := model
  obtain ⟨A⟩ := aux_nonempty_lem_94 aux_sym_1403
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  intro T s m wf tau hk hA he hN hmN J aux_sym_5952
  have hyp : AuxNs3967.AuxNs327 T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, h_step_46465⟩ := aux_le_lem_8539 hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.aux_sym_10003 aux_sym_8572 T.n m J nm aux_sym_5952
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_2994, aux_sym_5807, -⟩ := aux_sym_8572.aux_sym_5317
  obtain ⟨W, rfl, -⟩ := aux_sym_2994 d 2000 2000 (AuxNs5538.aux_lem_7009 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.aux_sym_3056 aux_sym_8572 T.n W.b W.C _ W.c₀ W.J W.t W.aux_sym_9862 hQ h_step_46465 t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := aux_sym_5807 W _ s₁ s₂
  exact aux_lem_11186 aux_sym_8572 st ⟨num, c₀ ▸ W.aux_sym_9862, hQ, n0, h_step_46465, t₂, sizes⟩ hyp t₃

end aux_sym_5167.E.AuxStruct286
