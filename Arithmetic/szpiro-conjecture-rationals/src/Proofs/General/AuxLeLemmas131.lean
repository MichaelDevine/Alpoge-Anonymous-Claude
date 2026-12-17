module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

theorem aux_le_lem_7865 {ε : ℝ} {K : ℕ} (h : NaturalInequalityAtInternal ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem aux_lem_7654 (hInt : auxDef_2113) (h_step_7039 : auxDef_4039) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) : auxDef_2696 (1 / 50) (K 49) := by
  have h_step_16492 : NaturalInequalityAtInternal (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact h_step_7039 _ _ (by norm_num) (by norm_num) (aux_le_lem_7865 h_step_16492) (hInt _ _ h_step_16492)

theorem aux_lem_22771 (hDiv : auxDef_11890) (h_step_16444 : auxDef_11743)
    (h_step_13558 : auxDef_6218) (h_step_55330 : complexNormExpDef_2) (h_step_14236 : AuxNs2166)
    (h_step_40455 : complexEnnrealNnrealDef) : auxDef_13404 auxDef_11450 :=
  h_step_13558 _ _ (h_step_16444 _ h_step_55330 hDiv) h_step_14236 h_step_40455 hDiv

theorem aux_lem_24727 (hLP : auxDef_2218) (h_step_46287 : logDef_39)
    (h_step_27016 : auxDef_2821) (h_step_14264 : auxDef_2475) (hSt : auxDef_9812)
    (h_step_55108 : auxDef_6515) (h_step_50900 : AuxNs1130) (h_step_13802 : AuxNs6108) (h_step_5293 : AuxNs5115)
    (h_step_50880 : AuxNs579) (h_step_48224 : complexDef_518) (h_step_32847 : aux_sym_6337)
    (h_step_26314 : aux_sym_8694) (h_step_39216 : weierstrassComplexEventuallyDef_2) (hE : AuxNs1700) (h_step_52329 : weierstrassDef_49) :
    weierstrassComplexLogDef_7 auxDef_9683 :=
  h_step_55108 _ (hSt _ (h_step_14264 _ (h_step_27016 auxDef_763 (by unfold auxDef_763; norm_num) h_step_50900 h_step_13802 hLP h_step_5293 h_step_50880
    h_step_46287)) h_step_48224 h_step_32847 h_step_26314 h_step_39216 hE) h_step_52329 hE

theorem aux_lem_20404 (h_step_48966 : auxDef_12129) (h_step_37329 : weierstrassComplexLogDef_7 auxDef_9683)
    (h_step_13558 : auxDef_13404 auxDef_11450) (h_step_56114 : AuxNs1978)
    (hCoeff : AuxNs4869) (h_step_28045 : auxDef_10300) (h_step_28906 : weierstrassComplexDef_28) :
    weierstrassComplexDef_24 auxDef_5445 :=
  h_step_48966 _ _ h_step_56114 hCoeff h_step_37329 h_step_28045 h_step_13558 h_step_28906

theorem aux_lem_3914 (h_step_5039 : auxDef_4129)
    (h_step_37329 : weierstrassComplexLogDef_7 auxDef_9683) (h_step_13558 : auxDef_13404 auxDef_11450)
    (h_step_40194 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) →
      weierstrassDef_64 (auxDef_10742 K))
    (h_step_56114 : AuxNs1978) (hCoeff : AuxNs4869) (h_step_5368 : weierstrassDef_51)
    (h_step_28045 : auxDef_10300) (h_step_28906 : weierstrassComplexDef_28) : auxDef_930 := fun K hK =>
  h_step_5039 _ _ _ h_step_56114 hCoeff h_step_5368 h_step_37329 h_step_28045 h_step_13558 h_step_28906 (h_step_40194 K hK)

theorem aux_lem_15556 (h_step_39894 : auxDef_2095) (h_step_18444 : auxDef_10198)
    (h_step_43202 : auxDef_4712) (aux_sym_7648 : auxDef_3073) (h_step_41315 : auxDef_10158)
    (hCB : auxDef_9402) (hDiv : auxDef_11890) (h_step_13558 : auxDef_13404 auxDef_11450)
    (h_step_32161 : complexDef_469) (h_step_55330 : complexNormExpDef_2) (h_step_14236 : AuxNs2166) (h_step_47246 : measurableComplexDef) :
    complexDerivNormDef_10 auxDef_12780 :=
  hCB _ _ _ (h_step_43202 _ _ h_step_32161 (h_step_18444 _ h_step_55330 h_step_14236 h_step_47246 h_step_13558) h_step_39894) aux_sym_7648
    (h_step_41315 _ h_step_32161 hDiv h_step_39894)

theorem aux_lem_13637 (hCS : auxDef_11333) (hCB : complexDerivNormDef_10 auxDef_12780)
    (h_step_56114 : AuxNs1978) (hCoeff : AuxNs4869) (h_step_5197 : weierstrassDef_37)
    (h_step_41842 : weierstrassComplexNormDef_2) : weierstrassComplexDerivDef auxDef_12006 :=
  hCS _ h_step_56114 hCoeff hCB h_step_5197 h_step_41842

theorem aux_lem_20398 (hSM : auxDef_4860) (h_step_18731 : auxDef_2276)
    (h_step_109 : auxDef_7110) (hNB : auxDef_6832) (h_step_16681 : auxDef_9355)
    (h_step_11312 : auxDef_10276) (hCB : complexDerivNormDef_10 auxDef_12780)
    (h_step_37329 : weierstrassComplexLogDef_7 auxDef_9683)
    (h_step_8240 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassComplexNormDef_7 (auxDef_3665 K))
    (h_step_35765 : ∀ K : ℕ, auxDef_2696 (1 / 50) K → auxDef_8933 (auxDef_9936 K))
    (h_step_48679 : ∀ K : ℕ, auxDef_2696 (1 / 50) K → finsetCardDef_10 (auxDef_3712 K))
    (hInt : auxDef_2113) (h_step_7039 : auxDef_4039) (h_step_18817 : weierstrassDef_67)
    (h_step_28854 : tendstoNhdsFilterDef_2) (h_step_20385 : auxDef_3177) (h_step_47775 : matrixDetSumDef)
    (h_step_56114 : AuxNs1978) (hCoeff : AuxNs4869) (h_step_22239 : weierstrassPrimeDef_13)
    (h_step_5368 : weierstrassDef_51) (h_step_35719 : weierstrassPrimeComplexDef_2) (h_step_5197 : weierstrassDef_37) :
    auxDef_11470 := by
  intro K hK
  have hS := aux_lem_7654 hInt h_step_7039 hK
  have h_step_41842 := hSM h_step_18817 h_step_28854
  have hL : auxDef_8933 (1 / (auxDef_7795 (K 49) : ℝ)) := h_step_35765 _ hS
  have h_step_3579 : weierstrassLinIndepComplexDef_6 (auxDef_3004 K) := h_step_18731 _ _ h_step_41842 h_step_20385 hL h_step_47775
  have hA : weierstrassLinIndepComplexDef_3 (auxDef_1799 K) :=
    h_step_109 _ _ _ _ _ h_step_56114 hCoeff h_step_5368 hCB (h_step_8240 K hK) h_step_41842 (h_step_48679 _ hS) h_step_3579
  exact ⟨hA, hNB _ _ _ _ h_step_56114 hCoeff h_step_22239 h_step_5368 h_step_37329 h_step_35719 h_step_11312 hCB (h_step_8240 K hK),
    h_step_16681 _ _ _ hA h_step_5197 h_step_41842 h_step_20385 hL h_step_47775, h_step_3579⟩

theorem aux_lem_11175 (hSM : auxDef_4860) (h_step_18731 : auxDef_2276)
    (hSB : auxDef_13133) (h_step_54421 : auxDef_9722)
    (h_step_11312 : auxDef_10276) (hCB : complexDerivNormDef_10 auxDef_12780)
    (h_step_37329 : weierstrassComplexLogDef_7 auxDef_9683)
    (h_step_8240 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassComplexNormDef_7 (auxDef_3665 K))
    (h_step_35765 : ∀ K : ℕ, auxDef_2696 (1 / 50) K → auxDef_8933 (auxDef_9936 K))
    (h_step_48679 : ∀ K : ℕ, auxDef_2696 (1 / 50) K → finsetCardDef_10 (auxDef_3712 K))
    (hInt : auxDef_2113) (h_step_7039 : auxDef_4039) (h_step_18817 : weierstrassDef_67)
    (h_step_28854 : tendstoNhdsFilterDef_2) (h_step_20385 : auxDef_3177) (h_step_47775 : matrixDetSumDef)
    (h_step_56114 : AuxNs1978) (hCoeff : AuxNs4869) (h_step_22239 : weierstrassPrimeDef_13)
    (h_step_5368 : weierstrassDef_51) (h_step_35719 : weierstrassPrimeComplexDef_2) : auxDef_3983 := by
  intro K hK
  have hS := aux_lem_7654 hInt h_step_7039 hK
  have h_step_41842 := hSM h_step_18817 h_step_28854
  have hL : auxDef_8933 (1 / (auxDef_7795 (K 49) : ℝ)) := h_step_35765 _ hS
  have h_step_3579 : weierstrassLinIndepComplexDef_6 (auxDef_3004 K) := h_step_18731 _ _ h_step_41842 h_step_20385 hL h_step_47775
  exact ⟨hSB _ _ _ _ _ _ _ h_step_56114 hCoeff h_step_22239 h_step_5368 h_step_37329 h_step_35719 h_step_11312 hCB (h_step_8240 K hK) h_step_41842
    (h_step_48679 _ hS) h_step_3579, h_step_54421 _ _ h_step_41842 h_step_20385 hL h_step_47775⟩

theorem aux_lem_22303 (hCA : auxDef_9243)
    (h_step_33250 : auxDef_930) (h_step_48398 : auxDef_11470) (h_step_18257 : weierstrassComplexDef_31)
    (h_step_56114 : AuxNs1978) (h_step_39814 : auxDef_12913) (h_step_5368 : weierstrassDef_51)
    (h_step_48224 : weierstrassDef_57) : auxDef_10405 := fun K hK hMod =>
  hCA _ _ h_step_18257 h_step_56114 h_step_39814 h_step_5368 h_step_48224 (h_step_33250 K hK) (h_step_48398 K hK).1 hMod

end AuxNs3019
