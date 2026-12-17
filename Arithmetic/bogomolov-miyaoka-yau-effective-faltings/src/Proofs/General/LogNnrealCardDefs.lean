import Proofs.Metric.ZmodDistExp
import Proofs.Measure.MeasureZmodExp2
import Proofs.Topology.ZmodPrimeFilter7
import Proofs.Matrix.MatrixZmodDist
import Proofs.Metric.ZmodPrimeDist7
import Proofs.General.AuxLemmas374
import Proofs.Metric.ZmodDistSqrt
import Proofs.General.EnnrealNnreal2
import Proofs.ZMod.ZmodPrimeFinset

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

structure AuxStruct244 : Prop where
  var : auxDef_14202
  aux_sym_5317 : auxDef_8241
  rep : aux_sym_96.auxDef_8072
  aux_sym_8335 : aux_sym_96.auxDef_2066
  fib : AuxNs430.auxDef_11036
  aux_sym_6726 : AuxNs430.auxDef_7553
  steps : AuxNs1675.auxDef_1350
  aux_sym_10485 : AuxNs96.auxDef_11415
  exact : AuxNs124.AuxStruct21
  aux_sym_4681 : AuxNs3967.sumDef_189

def cardDef_36 : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), aux_sym_6058 n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ finsetDef_304 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (finsetDef_304 J t Q).card ≤ t ^ 3
def logDef_13 : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (aux_decl_982 m : ℝ) ≤ J →
  (AuxNs5377 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ aux_decl_982 m

def auxDef_12605 : Prop := AuxStruct244 → expDef_54
def auxDef_13751 : Prop := AuxStruct244 → expDef_54 → auxDef_7559
def auxDef_7072 : Prop := AuxStruct244 → expDef_54 → auxDef_7559 → auxDef_3154
def auxDef_9211 : Prop := AuxStruct244 → expDef_54 → auxDef_7559 → auxDef_2933
def auxDef_9560 : Prop := AuxStruct244 → expDef_54 → auxDef_7559 → auxDef_3544
def auxDef_13350 : Prop := AuxStruct244 → AuxNs2823
def auxDef_9299 : Prop := AuxStruct244 → AuxNs2823 → AuxNs5326
def auxDef_4787 : Prop := AuxStruct244 → cardDef_74
def auxDef_12169 : Prop := AuxStruct244 → AuxNs2823 → distNnrealDef
def auxDef_867 : Prop := AuxStruct244 → expCardDef_2
def auxDef_8479 : Prop := AuxStruct244 → nnrealDef_135
def auxDef_836 : Prop := AuxStruct244 → nnrealDef_135 → nnrealDef_96
def auxDef_1165 : Prop := AuxStruct244 → distDef_3
def auxDef_12264 : Prop := AuxStruct244 → AuxNs5326 → cardDef_74 → distNnrealDef → AuxNs3586
def auxDef_8863 : Prop := AuxStruct244 → auxDef_158
def auxDef_11262 : Prop := AuxStruct244 → auxDef_855
def auxDef_2061 : Prop := AuxStruct244 → nnrealDef_206
def auxDef_13706 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs1140
def auxDef_10319 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226
def auxDef_5493 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → nnrealDef_36
def auxDef_685 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs5326 → nnrealDef_192
def auxDef_3819 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs2823 → AuxNs3586 → AuxNs1157
def auxDef_13818 : Prop := AuxStruct244 → nnrealDef_206 → distDef_3 → AuxNs719
def auxDef_10519 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → AuxNs5326 → cardDef_74 → distNnrealDef → distDef_3 → AuxNs719 → AuxNs6711
def auxDef_5072 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs1140 → cardDef_74 → AuxNs4398
def auxDef_8088 : Prop := AuxStruct244 → AuxNs6711 → AuxNs6804
def auxDef_3055 : Prop := AuxStruct244 → AuxNs2823 → AuxNs6711 → AuxNs4398 → AuxNs6804 → AuxNs4787
def auxDef_7192 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → nnrealDef_36 → AuxNs5326 → cardDef_74 → distNnrealDef → nnrealDef_116
def auxDef_343 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs1140 → expCardDef_2 → AuxNs6711 → nnrealDef_189
def auxDef_3677 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → AuxNs5326 → cardDef_74 → distNnrealDef → nnrealDef_69
def auxDef_8020 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs5326 → cardDef_74 → distNnrealDef → nnrealDef_135 → distLogNnrealDef_7
def auxDef_865 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs1140 → expCardDef_2 → logNnrealDef_9
def auxDef_9757 : Prop := AuxStruct244 → auxDef_5941
def auxDef_11592 : Prop := AuxStruct244 → AuxNs1627
def auxDef_4610 : Prop := AuxStruct244 → AuxNs1627 → nnrealEvalDef_3
def auxDef_3273 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → AuxNs2823 → AuxNs5326 → cardDef_74 → distNnrealDef → nnrealDef_113
def auxDef_2028 : Prop := AuxStruct244 → AuxNs2823 → AuxNs5326 → nnrealDef_137
def auxDef_10175 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → AuxNs5326 → cardDef_74 → distNnrealDef → AuxNs2823 → nnrealDef_137 → nnrealDef_44
def auxDef_5421 : Prop := AuxStruct244 → nnrealDef_226 → AuxNs2823 → AuxNs1627 → nnrealDef_225
def auxDef_8841 : Prop := AuxStruct244 → nnrealDef_203
def auxDef_13725 : Prop := AuxStruct244 → nnrealDef_206 → cardDef_74 → nnrealDef_203 → AuxNs6771
def auxDef_11218 : Prop := AuxStruct244 → AuxNs5326 → nnrealDef_96 → nnrealDef_225 → nnrealDef_203 → nnrealDef_142
def auxDef_4404 : Prop := AuxStruct244 → nnrealEvalDef_3 → AuxNs6771 → nnrealDef_142 → AuxNs4399
def auxDef_4932 : Prop := AuxStruct244 → AuxNs2823 → AuxNs5326 → AuxNs4399 → auxDef_158 → nnrealEvalDef
def auxDef_7739 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs5326 → cardDef_74 → distNnrealDef → auxDef_98
def auxDef_8748 : Prop := AuxStruct244 → AuxNs2823 → auxDef_5941 → AuxNs4399 → AuxNs1772
def auxDef_3333 : Prop := AuxStruct244 → AuxNs6771 → nnrealDef_142 → nnrealDef_197
def auxDef_11770 : Prop := AuxStruct244 → nnrealDef_206 → nnrealDef_226 → AuxNs2823 → AuxNs5326 → nnrealDef_96 → nnrealDef_113 → nnrealDef_225 → AuxNs6771 → nnrealDef_142 → AuxNs248
def auxDef_8650 : Prop := AuxStruct244 → nnrealDef_206 → AuxNs5326 → nnrealDef_96 → cardDef_74 → distNnrealDef → auxDef_855 → AuxNs4399 → nnrealEvalDef → auxDef_98 → Liouville
def AuxNs5061 : Prop := AuxStruct244 → nnrealDef_206 → cardDef_74 → AuxNs6771 → nnrealDef_142 → AuxNs353
def auxDef_7676 : Prop := AuxStruct244 → AuxNs4679
def auxDef_886 : Prop := AuxStruct244 → AuxNs1229
def auxDef_2561 : Prop := AuxStruct244 → AuxNs4679 → AuxNs1229 → AuxNs3569
def auxDef_676 : Prop := AuxStruct244 → AuxNs4679 → AuxNs1229 → AuxNs1627 → nnrealListDef_2 → nnrealDef_44 → AuxNs1772 → nnrealDef_197 → AuxNs248 → Liouville → AuxNs353 → AuxNs3569 → AuxNs2908
def auxDef_6492 : Prop := AuxStruct244 → cardDef_36
def auxDef_9821 : Prop := AuxStruct244 → logDef_13

structure AuxNs5867 : Prop where
  aux_sym_9129 : auxDef_12605
  aux_sym_8513 : auxDef_13751
  aux_sym_7212 : auxDef_7072
  aux_sym_7562 : auxDef_9211
  aux_sym_7178 : auxDef_9560
  aux_sym_2777 : auxDef_13350
  aux_sym_9045 : auxDef_9299
  aux_sym_7849 : auxDef_4787
  aux_sym_4745 : auxDef_12169
  aux_sym_5115 : auxDef_867
  aux_sym_7700 : auxDef_8479
  aux_sym_3173 : auxDef_836
  aux_sym_4086 : auxDef_1165
  aux_sym_9680 : auxDef_12264
  upperBound : auxDef_8863
  aux_sym_2436 : auxDef_11262
  aux_sym_9492 : auxDef_2061
  aux_sym_5788 : auxDef_13706
  aux_sym_5956 : auxDef_10319
  aux_sym_3845 : auxDef_5493
  aux_sym_10148 : auxDef_685
  aux_sym_7529 : auxDef_3819
  aux_sym_6576 : auxDef_13818
  aux_sym_7707 : auxDef_10519
  aux_sym_2413 : auxDef_5072
  aux_sym_7979 : auxDef_8088
  aux_sym_7094 : auxDef_3055
  aux_sym_10318 : auxDef_7192
  aux_sym_4561 : auxDef_343
  aux_sym_2911 : auxDef_3677
  aux_sym_6633 : auxDef_8020
  aux_sym_5090 : auxDef_865
  aux_sym_5564 : auxDef_9757
  aux_sym_7282 : auxDef_11592
  aux_sym_2278 : auxDef_4610
  aux_sym_4060 : auxDef_3273
  aux_sym_2440 : auxDef_2028
  aux_sym_1055 : auxDef_10175
  aux_sym_7680 : auxDef_5421
  aux_sym_3288 : auxDef_8841
  aux_sym_9546 : auxDef_13725
  aux_sym_8871 : auxDef_11218
  aux_sym_10065 : auxDef_4404
  aux_sym_1044 : auxDef_4932
  corner : auxDef_7739
  aux_sym_3586 : auxDef_8748
  aux_sym_8444 : auxDef_3333
  congruence : auxDef_11770
  liouville : auxDef_8650
  reduction : AuxNs5061
  aux_sym_10706 : auxDef_7676
  aux_sym_7772 : auxDef_886
  aux_sym_5710 : auxDef_2561
  aux_sym_3148 : auxDef_676
  aux_sym_3056 : auxDef_6492
  aux_sym_10003 : auxDef_9821

end aux_sym_5167.E.AuxStruct286
