module
public import Proofs.Prime.PrimeCoprimeFinset5
public import Proofs.Weierstrass.WeierstrassPrime3
public import Proofs.General.AuxExistsLemmas3

@[expose] public section

namespace AuxNs3019.AuxNs531

open aux_sym_4157 AuxNs3019.AuxNs2509

theorem aux_lem_18913 {C₁ C₂ : ℕ → ℕ} (h₁ : finsetCardDef_65 C₁)
    (h₂ : finsetCardDef_76 C₂) (h_step_18444 : finsetCardDef_50) (h_step_18185 : cardDef_112) (aux_sym_7634 : auxDef_2711)
    (h_step_32847 : primeDef_159) (h_step_39162 : finsetCardSumDef_22) (h_step_1296 : finsetSumDef_43)
    (h_step_21885 : cardDef_103) (h_step_14236 : auxDef_13273) (h_step_15674 : auxDef_5312) (h_step_15477 : auxDef_1552)
    (h_step_22293 : auxDef_4190) : finsetCardSumDef_16 C₁ C₂ :=
  h_step_22293 h_step_39162 h_step_1296 aux_sym_7634 (h_step_15477 h_step_21885 h_step_18185) C₁ C₂
    (h_step_15674 h_step_21885 C₁ C₂ (h_step_14236 h_step_32847 h_step_18444 C₁ C₂ h₁ h₂))

theorem aux_lem_31163 (h₁ : auxDef_2299) (h₂ : auxDef_5903)
    (h_step_40455 : ∀ C₁ C₂, finsetCardDef_65 C₁ → finsetCardDef_76 C₂ → finsetCardSumDef_16 C₁ C₂)
    (h_step_18444 : finsetCardDef_50) (h_step_28906 : measureDef_14) (hCoeff : finsetSumProdDef) (h_step_5210 : auxDef_10431)
    (h_step_22293 : auxDef_13016) : auxDef_895 :=
  fun K C hK hC => h_step_22293 hCoeff h_step_28906 _ _ (h₂ K C hK hC) (h_step_5210 h_step_18444 _ (h₁ K C hK hC))
    (h_step_40455 _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem aux_lem_30448 (h : auxDef_895)
    (h_step_37416 : auxDef_8062 aux_sym_10456) (h_step_4106 : auxDef_10277) :
    auxDef_4630 := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC aux_sym_10456 h_step_37416 n X hX
  have himage := (h_step_4106 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (h_step_4106 X).injOn.ncard_image]
  exact hb

theorem aux_lem_3169 (h : auxDef_4630) : auxDef_6548 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := aux_exists_lem_396 hA
  obtain ⟨C, hC⟩ := aux_exists_lem_119 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨auxDef_4026 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem aux_lem_1292 (h : auxDef_6548) (hPos : auxDef_9452)
    (h_step_37416 : auxDef_8062 aux_sym_10456) (h_step_47153 : auxDef_7749) :
    auxDef_3713 :=
  fun hA hC => h_step_47153 (hPos aux_sym_10456 h_step_37416).2 (h hA hC)

end AuxNs3019.AuxNs531
