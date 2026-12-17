import Proofs.NumberField.NumberFieldPrimeLog
import Proofs.General.AuxLemmas1399
import Proofs.NumberField.NumberFieldPlaceFinrank67
import Proofs.General.NnrealCardLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

theorem aux_lem_12498 (h_step_51866 : nnrealDef_206) (ref : nnrealDef_192) (good : AuxNs1157)
    (aux_sym_5846 : AuxNs6711) (top : AuxNs4787)
    (aux_sym_5421 : nnrealDef_116) (small : nnrealDef_189) (aux_sym_7026 : nnrealDef_69) (aux_sym_4519 : distLogNnrealDef_7)
    (aux_sym_8187 : logNnrealDef_9) :
    nnrealListDef_2 := by
  intro A n ι _ _ K dep τ hK sh aux_sym_9663 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, aux_sym_7175, clean⟩ := good K dep τ hK.num sh R aux_sym_9663 M hc hM hM'
  obtain ⟨aux_sym_4537, mv, aux_sym_3119, off⟩ := aux_sym_8187 K dep τ hK.num sh R q m hq
  have r := h_step_51866 K dep τ hK.num sh
  refine ⟨⟨q, R.aux_sym_283 q m, R.F, aux_decl_53 K dep ∘ aux_sym_363 K dep τ, fun l => m * aux_sym_74 K τ l, mv, hq.le,
    ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ 0).2.1, R.fld_1525, fun α => ⟨(r.kind.2 α ▸ (r.size (aux_sym_363 K dep τ α)).1 :),
        (r.size _).2⟩, aux_sym_4537, aux_sym_3119, fun z hz => (off z hz).2,
    (aux_sym_5846 K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        aux_sym_5421 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, aux_sym_7175, fun ω hω hτ =>
        ⟨R.aux_sym_8456 q m ω, ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ 0).2.1,
    aux_sym_7026 K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      aux_sym_4519 K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure AuxStruct41 : Prop where
  aux_sym_4862 : auxDef_10012
  aux_sym_8249 : auxDef_9685
  transfer : auxDef_4231
  aux_sym_6040 : auxDef_10429
  aux_sym_7429 : auxDef_2014
  aux_sym_10305 : auxDef_4283
  aux_sym_5561 : auxDef_8987
  aux_sym_7547 : auxDef_9206
  aux_sym_1095 : auxDef_13188
  aux_sym_9008 : auxDef_2794
  aux_sym_9363 : auxDef_4632
  aux_sym_1533 : auxDef_4670
  aux_sym_6500 : auxDef_3949
  aux_sym_4328 : auxDef_1321
  aux_sym_10821 : auxDef_13580
  aux_sym_8940 : auxDef_4121
  midpoint : auxDef_11484
  aux_sym_5813 : auxDef_11274
  aux_sym_6033 : auxDef_2192
  aux_sym_6349 : auxDef_1623
  aux_sym_10115 : auxDef_12208

theorem aux_lem_1086 (arith : ∃ A : aux_sym_279, matrixDef_145 A) (extend : numberFieldDef_224)
    (aux_sym_8186 : auxDef_5014) (h_step_8657 : AuxNs2340)
    (aux_sym_8425 : numberFieldDef_100) (h_step_54411 : numberFieldDef_203)
    (level : logFinsetCardDef_3) (aux_sym_6199 : AuxStruct41)
    (st : AuxNs5867) : AuxNs1676 := by
  have aux_sym_4862 : auxDef_9707 := aux_sym_6199.aux_sym_4862 h_step_8657
  have aux_sym_8249 : AuxNs2119 := aux_sym_6199.aux_sym_8249
  have transfer : AuxNs228 := aux_sym_6199.transfer aux_sym_4862
  have aux_sym_6040 : nnrealSumDef_8 := aux_sym_6199.aux_sym_6040
  have aux_sym_7429 : AuxNs2398 := aux_sym_6199.aux_sym_7429
  have aux_sym_10305 : nnrealDef_185 := aux_sym_6199.aux_sym_10305
  have aux_sym_5561 : AuxNs6484 := aux_sym_6199.aux_sym_5561
  have aux_sym_7547 : AuxNs1497 := aux_sym_6199.aux_sym_7547
  have aux_sym_1095 : AuxNs2293 := aux_sym_6199.aux_sym_1095 aux_sym_4862 transfer aux_sym_7429
  have aux_sym_9008 : AuxNs4610 := aux_sym_6199.aux_sym_9008 aux_sym_4862 transfer aux_sym_7429 aux_sym_10305
  have aux_sym_9363 : zmodDistSumDef := aux_sym_6199.aux_sym_9363 aux_sym_4862 aux_sym_8249
  have aux_sym_1533 : AuxNs3897 := aux_sym_6199.aux_sym_1533 aux_sym_4862 aux_sym_7429 aux_sym_9363
  have aux_sym_6500 : auxDef_8664 := aux_sym_6199.aux_sym_6500 aux_sym_4862 transfer aux_sym_7429
  have aux_sym_4328 : AuxNs2321 := aux_sym_6199.aux_sym_4328
  have aux_sym_10821 : finsetCardDef_14 := aux_sym_6199.aux_sym_10821 aux_sym_4862 transfer aux_sym_4328
  have aux_sym_8940 : AuxNs6281 := aux_sym_6199.aux_sym_8940 transfer aux_sym_10821
  have midpoint : AuxNs286 := aux_sym_6199.midpoint
  have aux_sym_5813 : AuxNs3463 := aux_sym_6199.aux_sym_5813 aux_sym_7429 aux_sym_10305
  have aux_sym_6033 : distNnrealDef_2 := aux_sym_6199.aux_sym_6033
  have aux_sym_6349 : cardDef_152 := aux_sym_6199.aux_sym_6349
  have aux_sym_10115 : auxDef_13802 := aux_sym_6199.aux_sym_10115 h_step_8657
  have finish : AuxNs182 := st.finish aux_sym_4862 aux_sym_6040 aux_sym_7429 aux_sym_10305
  have aux_sym_2270 : AuxNs5493 := st.aux_sym_2270 aux_sym_4862 aux_sym_7429 aux_sym_10305 aux_sym_5561 finish
  have aux_sym_1142 : AuxNs5013 := st.aux_sym_1142 aux_sym_4862 transfer aux_sym_5561 aux_sym_5813 finish
  have aux_sym_5616 : AuxNs4321 := st.aux_sym_5616 aux_sym_4862 aux_sym_8249 aux_sym_7429 aux_sym_10305 aux_sym_5561 aux_sym_9363
      aux_sym_6033 finish
  have aux_sym_10499 : AuxNs3647 := st.aux_sym_10499 aux_sym_4862 aux_sym_6040 aux_sym_7429 aux_sym_10305 aux_sym_5561
      aux_sym_9008 finish
  have aux_sym_457 : AuxNs1976 := st.aux_sym_457 aux_sym_4862 aux_sym_10305 aux_sym_5561 aux_sym_7547 finish
  have aux_sym_2193 : AuxNs2989 := st.aux_sym_2193 aux_sym_8425
  have aux_sym_5648 : sumDef_146 := st.aux_sym_5648
  have aux_sym_8726 : matrixDetDef_23 := st.aux_sym_8726 aux_sym_5648
  have swapAt : auxDef_13426 := st.swapAt aux_sym_7429 aux_sym_5648
  have aux_sym_2878 : auxDef_5537 := st.aux_sym_2878 aux_sym_7429 aux_sym_5648
  have aux_sym_808 : AuxNs1654 := st.aux_sym_808 aux_sym_5561
  have aux_sym_7092 : nnrealSumDef_21 := st.aux_sym_7092 aux_sym_4862 aux_sym_1533 aux_sym_5648
  have aux_sym_9288 : AuxNs5797 := st.aux_sym_9288 aux_sym_4862 aux_sym_8249 aux_sym_10305 aux_sym_5561 aux_sym_1095 aux_sym_6040
      swapAt aux_sym_7092
  have aux_sym_566 : distLogNnrealDef := st.aux_sym_566
  have aux_sym_9210 : AuxNs4601 := st.aux_sym_9210 aux_sym_4862 aux_sym_8249 aux_sym_7429 aux_sym_10305 aux_sym_5561
      aux_sym_1095
    aux_sym_6040 aux_sym_6033 finish aux_sym_5648 aux_sym_2878 aux_sym_7092 aux_sym_9288 aux_sym_566
  have aux_sym_4660 : AuxNs3618 := st.aux_sym_4660 aux_sym_4862 aux_sym_8249 aux_sym_10305 aux_sym_5561 aux_sym_1095
      aux_sym_6040 finish
    aux_sym_5648 swapAt aux_sym_7092 aux_sym_9288 aux_sym_566
  have aux_sym_1720 : matrixDetCardDef_6 := st.aux_sym_1720 aux_sym_4862 aux_sym_10305 aux_sym_5561 finish aux_sym_2270 aux_sym_1142
      aux_sym_5648 aux_sym_8726
  have aux_sym_2276 : expCardSumDef := st.aux_sym_2276 aux_sym_8249 aux_sym_2270 aux_sym_10499 aux_sym_5648 aux_sym_808
      aux_sym_4660 aux_sym_1720
  have aux_sym_3646 : logDef_121 := st.aux_sym_3646 aux_sym_2270 aux_sym_1142 aux_sym_5616 aux_sym_10499 aux_sym_457
  have aux_sym_3406 : auxDef_12221 := st.aux_sym_3406 aux_sym_2270 aux_sym_3646
  have aux_sym_4100 : finsetCardSumDef_17 := st.aux_sym_4100 aux_sym_2270 aux_sym_5648 aux_sym_808 aux_sym_9210 aux_sym_1720
  have aux_sym_3540 : auxDef_11341 := st.aux_sym_3540 aux_sym_4100 aux_sym_2276 aux_sym_1720
  have aux_sym_2503 : cardDef_44 := st.aux_sym_2503 aux_sym_8249 aux_sym_5648 aux_sym_808 aux_sym_4660 aux_sym_2276
      aux_sym_3540
    aux_sym_1720
  have aux_sym_2777 : AuxNs2823 := st.aux_sym_2777 transfer
  have aux_sym_9045 : AuxNs5326 := st.aux_sym_9045 aux_sym_4862 transfer aux_sym_7429 aux_sym_10305 aux_sym_6500 aux_sym_2777
  have aux_sym_9893 : AuxNs4971 := st.aux_sym_9893
  have aux_sym_8396 : AuxNs4176 := st.aux_sym_8396 aux_sym_4862 aux_sym_7429 aux_sym_9045 aux_sym_9893
  have aux_sym_3173 : nnrealDef_96 := st.aux_sym_3173 aux_sym_9045 aux_sym_9893
  have aux_sym_7655 : AuxNs2765 := st.aux_sym_7655 aux_sym_5561
  have aux_sym_4745 : distNnrealDef := st.aux_sym_4745 aux_sym_4862 aux_sym_6040 aux_sym_10305 aux_sym_1095 aux_sym_2777
  have aux_sym_4086 : distDef_3 := st.aux_sym_4086
  have aux_sym_9976 : nnrealCardSumDef_6 := st.aux_sym_9976 aux_sym_4862 aux_sym_7429 aux_sym_10305 aux_sym_9008 aux_sym_9893
  have aux_sym_2161 : AuxNs801 := st.aux_sym_2161 aux_sym_4862 aux_sym_8249 aux_sym_10305 aux_sym_1533
  have aux_sym_9680 : AuxNs3586 := st.aux_sym_9680 aux_sym_4862 aux_sym_8249 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745 aux_sym_2161
  have aux_sym_7475 : AuxNs3774 := st.aux_sym_7475 aux_sym_4862 transfer aux_sym_10305 aux_sym_5813 aux_sym_2777
  have aux_sym_5050 : AuxNs6246 := st.aux_sym_5050 aux_sym_2777 aux_sym_9045 aux_sym_7655 aux_sym_4745 aux_sym_7475
  have upperBound : auxDef_158 := st.upperBound
  have aux_sym_2436 : auxDef_855 := st.aux_sym_2436
  have aux_sym_9492 : nnrealDef_206 := st.aux_sym_9492
  have aux_sym_5788 : AuxNs1140 := st.aux_sym_5788 aux_sym_9492
  have aux_sym_5956 : nnrealDef_226 := st.aux_sym_5956 aux_sym_6040 aux_sym_9492
  have aux_sym_3845 : nnrealDef_36 := st.aux_sym_3845 aux_sym_6040 aux_sym_9492 aux_sym_5956
  have aux_sym_10148 : nnrealDef_192 := st.aux_sym_10148 aux_sym_9492 aux_sym_9976 aux_sym_8396 aux_sym_5050
  have aux_sym_7529 : AuxNs1157 := st.aux_sym_7529 aux_sym_4862 transfer aux_sym_9492 aux_sym_2777 aux_sym_9680
  have aux_sym_6576 : AuxNs719 := st.aux_sym_6576 aux_sym_9492 aux_sym_4086
  have aux_sym_7707 : AuxNs6711 := st.aux_sym_7707 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7655 aux_sym_4745
      aux_sym_4086 aux_sym_6576
  have aux_sym_2413 : AuxNs4398 := st.aux_sym_2413 aux_sym_4862 aux_sym_9492 aux_sym_5788 aux_sym_7655
  have aux_sym_6795 : AuxNs4707 := st.aux_sym_6795 midpoint aux_sym_5956
  have aux_sym_7979 : AuxNs6804 := st.aux_sym_7979 aux_sym_7707 aux_sym_6795
  have aux_sym_7094 : AuxNs4787 := st.aux_sym_7094 aux_sym_6500 aux_sym_8940 aux_sym_2777 aux_sym_7707 aux_sym_2413
      aux_sym_7979
  have aux_sym_10318 : nnrealDef_116 := st.aux_sym_10318 aux_sym_9492 aux_sym_5956 aux_sym_3845 aux_sym_8396 aux_sym_7655 aux_sym_4745
  have aux_sym_4561 : nnrealDef_189 := st.aux_sym_4561 aux_sym_9492 aux_sym_5788 aux_sym_7655 aux_sym_7707
  have aux_sym_2911 : nnrealDef_69 := st.aux_sym_2911 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7655 aux_sym_4745
  have aux_sym_6633 : distLogNnrealDef_7 := st.aux_sym_6633 aux_sym_9492 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745
  have aux_sym_5090 : logNnrealDef_9 := st.aux_sym_5090 aux_sym_9492 aux_sym_5788 aux_sym_7655
  have aux_sym_2278 : nnrealEvalDef_3 := st.aux_sym_2278 aux_sym_7429 aux_sym_9893
  have aux_sym_4060 : nnrealDef_113 := st.aux_sym_4060 aux_sym_6500 aux_sym_9492 aux_sym_5956 aux_sym_2777 aux_sym_9045
      aux_sym_7655 aux_sym_4745
  have aux_sym_2440 : nnrealDef_137 := st.aux_sym_2440 aux_sym_6500 aux_sym_2777 aux_sym_9045
  have aux_sym_1055 : nnrealDef_44 := st.aux_sym_1055 aux_sym_9492 aux_sym_5956 aux_sym_9976 aux_sym_9045 aux_sym_7655 aux_sym_4745 aux_sym_2777
      aux_sym_2440
  have aux_sym_7680 : nnrealDef_225 := st.aux_sym_7680 aux_sym_4862 aux_sym_7429 aux_sym_10305 aux_sym_2777
  have aux_sym_3288 : nnrealDef_203 := st.aux_sym_3288 aux_sym_4862
  have aux_sym_9546 : AuxNs6771 := st.aux_sym_9546 aux_sym_4862 aux_sym_9492 aux_sym_7655 aux_sym_3288
  have aux_sym_8871 : nnrealDef_142 := st.aux_sym_8871 aux_sym_9045 aux_sym_9893 aux_sym_3173 aux_sym_7680 aux_sym_3288
  have aux_sym_10065 : AuxNs4399 := st.aux_sym_10065 aux_sym_4862 aux_sym_2278 aux_sym_9546 aux_sym_8871
  have aux_sym_1044 : nnrealEvalDef := st.aux_sym_1044 aux_sym_6500 aux_sym_2777 aux_sym_9045 aux_sym_10065 upperBound
  have corner : auxDef_98 := st.corner aux_sym_6040 aux_sym_9492 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745
  have aux_sym_3586 : AuxNs1772 := st.aux_sym_3586 aux_sym_6500 aux_sym_2777 aux_sym_9893 aux_sym_10065
  have aux_sym_8444 : nnrealDef_197 := st.aux_sym_8444 aux_sym_9893 aux_sym_9546 aux_sym_8871
  have congruence : AuxNs248 := st.congruence aux_sym_8249 aux_sym_2777 aux_sym_9045 aux_sym_9893 aux_sym_3173 aux_sym_2161
      aux_sym_4060
    aux_sym_7680 aux_sym_9546 aux_sym_8871
  have liouville : Liouville := st.liouville aux_sym_9492 aux_sym_9045 aux_sym_9893 aux_sym_3173 aux_sym_7655 aux_sym_4745
      aux_sym_2436
    aux_sym_10065 aux_sym_1044 corner
  have reduction : AuxNs353 := st.reduction aux_sym_4862 aux_sym_8249 aux_sym_9492 aux_sym_7655 aux_sym_9546
      aux_sym_8871
  have aux_sym_10706 : AuxNs4679 := st.aux_sym_10706
  have aux_sym_7772 : AuxNs1229 := st.aux_sym_7772
  have aux_sym_5710 : AuxNs3569 := st.aux_sym_5710 aux_sym_8249 aux_sym_10706
  have aux_sym_7282 : AuxNs1627 := st.aux_sym_7282 aux_sym_9893
  have h_step_33526 : nnrealListDef_2 := aux_lem_12498 aux_sym_9492 aux_sym_10148 aux_sym_7529 aux_sym_7707
      aux_sym_7094 aux_sym_10318
    aux_sym_4561 aux_sym_2911 aux_sym_6633 aux_sym_5090
  have aux_sym_3148 : AuxNs2908 := st.aux_sym_3148 aux_sym_10706 aux_sym_7772 aux_sym_7282 h_step_33526
      aux_sym_1055
    aux_sym_3586 aux_sym_8444 congruence liouville reduction aux_sym_5710
  have aux_sym_2002 : numberFieldDef_63 := st.aux_sym_2002
  have aux_sym_3056 : cardDef_36 := st.aux_sym_3056 aux_sym_6349
  have aux_sym_9129 : expDef_54 := st.aux_sym_9129
  have aux_sym_2766 : auxDef_645 := st.aux_sym_2766 aux_sym_9129
  have aux_sym_4580 : auxDef_8402 := st.aux_sym_4580 h_step_8657 aux_sym_3056 aux_sym_9129
  have aux_sym_872 : auxDef_3444 := st.aux_sym_872 aux_sym_9129 aux_sym_2766 aux_sym_4580 aux_sym_3406
  have aux_sym_761 : AuxNs3043 := st.aux_sym_761 aux_sym_8249 aux_sym_9129
  have aux_sym_3274 : auxDef_2254 := st.aux_sym_3274 aux_sym_4862 aux_sym_8249 aux_sym_10305 aux_sym_2270 aux_sym_2503 aux_sym_9129
      aux_sym_2766
    aux_sym_4580 aux_sym_872
  intro F _ _ T s m J hyp one aux_sym_5952
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := aux_nonempty_lem_42 A₀
  obtain ⟨B, dg, aux_sym_8652⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.AuxStruct286.aux_le_lem_8539 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := aux_sym_2002 F T.n m J n0 nm aux_sym_5952
  obtain ⟨G⟩ := h_step_54411 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := aux_sym_2193 F
  obtain ⟨s₁, s₂⟩ := aux_sym_3056 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, aux_sym_7269, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : AuxStruct6 := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, aux_sym_7136⟩ := aux_sym_10115 (A := A) S₀ ξ (aux_sym_8186 A) (S₀.fld_2906.trans num.aux_sym_10288.2.1) cont
  have pre : AuxStruct28 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, aux_sym_7269, aux_sym_7136, sizes, aux_sym_8652⟩
  exact aux_sym_3148 (A := A) T (auxDef_14240 S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨aux_sym_761 pre, (aux_sym_3274 pre).1, (aux_sym_3274 pre).2⟩ hyp one rfl tol

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
