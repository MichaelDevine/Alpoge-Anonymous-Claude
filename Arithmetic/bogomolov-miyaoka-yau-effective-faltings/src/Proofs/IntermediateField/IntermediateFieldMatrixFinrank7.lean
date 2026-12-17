import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem aux_decl_351 (k : AuxStruct41) (it : linearMapDef_73) (h1 : AuxStruct10) (h2 : AuxNs101) (h3 : auxDef_122) (h4 : auxDef_12271) (h5 : AuxNs6834)
    (aux_sym_10106 : AuxNs5430) (h7 : AuxNs6155) (h_step_21241 : AuxNs4757) (h_step_256 : AuxNs5070) (h_step_42554 : AuxNs289) (h_step_11541 : AuxNs4457) (h12 : auxDef_8210) (h13 : AuxNs3990)
    (h_step_24143 : AuxNs5285) (h_step_8262 : AuxNs3114) (h_step_17156 : AuxNs1722) : AuxNs1184 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have aux_sym_6281 := k.fld_761.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * aux_sym_2928 Ω F - 2 := by
    have : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * aux_sym_2928 Ω F - 2 with h_step_21211
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, h_step_42075, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := aux_sym_6281.aux_sym_7738 N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.aux_sym_5632.fld_2430 L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have aux_sym_5417 := aux_sym_10106 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.fld_1326
    exact ⟨c, fun v aux_sym_6589 => hc v ((hball b v).1 aux_sym_6589)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', h_step_22923, hst, aux_sym_8921⟩ :=
    h_step_21241 L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ aux_sym_5417 (by positivity)
  have s1 : AuxNs46 ((1 / 3 : ℝ) • y) := aux_sym_6281.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : AuxNs46 ((-χ / 3) • aux_sym_7170 ν E.Ξ) := aux_sym_6281.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : AuxNs46 ((1 / 3 : ℝ) • y + (-χ / 3) • aux_sym_7170 ν E.Ξ) := aux_sym_6281.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : aux_sym_181 ((1 / 3 : ℝ) • y + (-χ / 3) • aux_sym_7170 ν E.Ξ) = 1 / 3 * aux_sym_181 y + -χ / 3 * aux_sym_181 (aux_sym_7170 ν E.Ξ) := by
    rw [aux_sym_6281.fld_1035.add _ _ s1 s2, aux_sym_6281.fld_1035.smul _ _ hy, aux_sym_6281.fld_1035.smul _ _ hls]
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := h_step_256 L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, aux_sym_838, aux_sym_2364⟩ => by
    have := hl b m m' (fun v aux_sym_6589 => p1 v ((hball b v).1 aux_sym_6589)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) aux_sym_838
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_step_20461, G, hS⟩ := h_step_42554 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((h_step_17156 L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := h_step_11541 L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' h_step_22923
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz h_step_20461 m1 aux_sym_1112 aux_sym_9946
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := h_step_24143 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have aux_sym_7858 := h_step_8262 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have aux_sym_755 := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at aux_sym_755
  have aux_sym_6595 := mul_le_mul_of_nonneg_right aux_sym_8921 hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at aux_sym_6595
  linarith

theorem aux_lem_324
    (aux_sym_2088 : auxDef_12325) (aux_sym_7510 : auxDef_10870) (aux_sym_633 : auxDef_2862) (aux_sym_9651 : auxDef_9997) (aux_sym_4164 : auxDef_11048)
    (aux_sym_4756 : auxDef_3241) (aux_sym_7780 : auxDef_10226) (aux_sym_2969 : auxDef_5536) (aux_sym_5192 : auxDef_3625)
    (aux_sym_8789 : auxDef_13268) (aux_sym_10881 : auxDef_11309) (aux_sym_2632 : auxDef_12879) (aux_sym_4557 : auxDef_7803)
    (aux_sym_6044 : auxDef_6368) (aux_sym_2484 : auxDef_5899) (aux_sym_855 : auxDef_6881) (aux_sym_6911 : auxDef_5377) (aux_sym_9168 : auxDef_13336)
    (aux_sym_9812 : auxDef_9337) (aux_sym_392 : auxDef_6822) (aux_sym_10187 : AuxNs6505) (aux_sym_411 : auxDef_2981) (aux_sym_1566 : auxDef_403)
    (aux_sym_9524 : auxDef_6930) (aux_sym_7199 : auxDef_7768) (aux_sym_666 : auxDef_6430) (aux_sym_1731 : auxDef_11719)
    (aux_sym_5483 : auxDef_5575) (aux_sym_6585 : auxDef_9515) (aux_sym_2981 : auxDef_8184) (aux_sym_7696 : auxDef_8127) (aux_sym_5738 : auxDef_2147)
    (aux_sym_6800 : auxDef_12829) (aux_sym_4683 : auxDef_5963) (aux_sym_5759 : auxDef_8741) (aux_sym_4090 : auxDef_2191)
    (aux_sym_7559 : auxDef_14105) (aux_sym_8520 : auxDef_9447) (aux_sym_4496 : auxDef_10876) (aux_sym_503 : auxDef_1062)
    (aux_sym_10346 : auxDef_12451) (aux_sym_4835 : auxDef_10129) (aux_sym_3245 : auxDef_10459) (aux_sym_2170 : auxDef_6484)
    (aux_sym_7204 : auxDef_6621) (aux_sym_3959 : auxDef_7440) (aux_sym_8640 : auxDef_8864) (aux_sym_9708 : auxDef_2817)
    (aux_sym_5964 : auxDef_3791) (aux_sym_8487 : auxDef_13717) (aux_sym_6706 : auxDef_12994) (aux_sym_1336 : auxDef_9548) (aux_sym_895 : auxDef_2728)
    (aux_sym_2688 : auxDef_10908) (aux_sym_2983 : AuxNs4951) (aux_sym_10860 : auxDef_3858) (aux_sym_10630 : auxDef_5022) (aux_sym_4004 : auxDef_2779)
    (aux_sym_3222 : auxDef_12627) (aux_sym_5689 : auxDef_3959) (aux_sym_4069 : auxDef_1847) (aux_sym_8379 : auxDef_2445) (aux_sym_3733 : auxDef_13064)
    (aux_sym_9109 : auxDef_9046) (aux_sym_2236 : auxDef_7854) :
    AuxStruct41 → AuxStruct222 → AuxNs3358.intermediateFieldLinIndepAlgHomDef → linearMapDef_73 → submoduleFinsetDef_5 → finsetSumDef_145 → AuxNs1184 := by
  intro k aux_sym_3262 aux_sym_8367 it aux_sym_3644 aux_sym_3
  have h_step_34325 : AuxNs6834 := aux_sym_2088 k
  have h_step_25888 : AuxNs5430 := aux_sym_7510 k
  have h_step_52578 : AuxNs6155 := aux_sym_633 k
  have h_step_26632 : AuxNs5155 := aux_sym_9651 k h_step_52578
  have h_step_33731 : AuxNs6894 := aux_sym_4164 k
  have h_step_43340 : AuxNs2090 := aux_sym_4756 k
  have h_step_48558 : AuxNs4592 := aux_sym_7780 k aux_sym_3262 h_step_43340
  have h_step_27336 : AuxNs4757 := aux_sym_2969 k h_step_26632 h_step_33731 h_step_48558
  have h_step_24566 : AuxNs3500 := aux_sym_5192 k aux_sym_3262
  have h_step_22222 : auxDef_10629 := aux_sym_8789
  have h_step_30962 : AuxNs3953 := aux_sym_10881 k aux_sym_3262 h_step_22222
  have h_step_19326 : AuxNs5710 := aux_sym_2632 k aux_sym_3262 h_step_22222
  have h_step_13998 : AuxNs2243 := aux_sym_4557
  have h_step_9676 : AuxNs5648 := aux_sym_6044
  have h_step_27548 : AuxNs6419 := aux_sym_2484 aux_sym_8367 h_step_13998 h_step_9676
  have h_step_29632 : AuxNs4457 := aux_sym_855 k aux_sym_3262 h_step_22222
  have h_step_2040 : AuxNs4436 := aux_sym_6911 k aux_sym_3262 h_step_22222 h_step_27548
  have h_step_21067 : AuxNs1487 := aux_sym_9168 k aux_sym_3262 h_step_22222
  have h_step_53738 : AuxNs2071 := aux_sym_9812 k aux_sym_3262 h_step_22222
  have h_step_16808 : AuxNs3808 := aux_sym_392 k aux_sym_3262 h_step_22222 h_step_43340 h_step_30962 h_step_19326 h_step_53738
  have h_step_53390 : AuxNs3990 := aux_sym_10187 k aux_sym_3262 h_step_22222 aux_sym_3644 aux_sym_3 h_step_43340 h_step_24566 h_step_2040 h_step_21067 h_step_16808
  have h_step_21251 : AuxNs3 := aux_sym_411 k aux_sym_3262
  have h_step_34636 : AuxNs324 := aux_sym_1566 k aux_sym_3262 h_step_21251
  have h_step_25152 : AuxNs2266 := aux_sym_9524 k aux_sym_3262
  have h_step_53242 : AuxNs4953 := aux_sym_7199 k aux_sym_3262
  have h_step_14007 : AuxNs3227 := aux_sym_666 k aux_sym_3262 h_step_53242
  have h_step_3443 : AuxNs395 := aux_sym_1731 k aux_sym_3262
  have h_step_34170 : AuxNs3628 := aux_sym_5483 k aux_sym_3262 h_step_53242 h_step_3443
  have h_step_22626 : AuxNs5398 := aux_sym_6585 k aux_sym_3262
  have h_step_52815 : AuxNs5785 := aux_sym_2981 k aux_sym_3262 h_step_34636 h_step_22626
  have h_step_31926 : Span := aux_sym_7696 k aux_sym_3262 h_step_22626
  have h_step_10333 : AuxNs58 := aux_sym_5738 k aux_sym_3262
  have h_step_4740 : AuxNs2708 := aux_sym_6800 k aux_sym_3262
  have h_step_4267 : AuxNs897 := aux_sym_4683 k aux_sym_3262 h_step_21251 h_step_31926 h_step_10333 h_step_4740
  have h_step_10855 : AuxNs6907 := aux_sym_5759 k aux_sym_3262 h_step_25152
  have h_step_9186 : AuxNs2049 := aux_sym_4090 k aux_sym_3262 h_step_25152
  have h_step_36987 : aux_sym_3229 := aux_sym_7559 k aux_sym_3262
  have h_step_51794 : AuxNs1300 := aux_sym_8520 k
  have h_step_23619 : AuxNs3468 := aux_sym_4496 k aux_sym_3262
  have h_step_27801 : AuxNs2711 := aux_sym_503 k aux_sym_3262 h_step_25152 h_step_23619
  have h_step_37724 : AuxNs5966 := aux_sym_10346 k
  have h_step_17595 : AuxNs393 := aux_sym_4835 k
  have h_step_26351 : AuxStruct10 := aux_sym_3245 k aux_sym_3262
  have h_step_8800 : AuxNs101 := aux_sym_2170 k
  have h_step_37509 : AuxNs5574 := aux_sym_7204 k
  have h_step_15563 : AuxNs5317 := aux_sym_3959 k
  have h_step_36586 : AuxNs6753 := aux_sym_8640 k
  have h_step_39116 : AuxNs407 := aux_sym_9708 k
  have h_step_30716 : AuxStruct286 := aux_sym_5964 k
  have h_step_17039 : AuxNs1830 := aux_sym_895 k
  have h_step_39672 : AuxNs6799 := aux_sym_2688 k aux_sym_3262
  have h_step_56095 : AuxNs1254 := aux_sym_10630
  have h_step_6365 : AuxNs1722 := aux_sym_4004 k
  have h_step_30548 : AuxNs4035 := aux_sym_5689 k aux_sym_3262 h_step_6365
  have h_step_8282 : finrankAlgHomDef_7 := aux_sym_4069 k h_step_56095 h_step_6365 h_step_30548
  have h_step_39717 : AuxNs5285 := aux_sym_8379 k aux_sym_3262 h_step_6365
  have h_step_903 : AuxNs3114 := aux_sym_3733 k aux_sym_3262 h_step_25152 h_step_39672 h_step_6365 h_step_39717
  have h_step_9134 : auxDef_8210 := aux_sym_2236 k h_step_8800 h_step_6365 h_step_8282 h_step_39717 h_step_903
  have h_step_23415 : auxDef_2936 := aux_sym_10984 h_step_14007 h_step_34170 h_step_52815 h_step_4267 h_step_10855 h_step_9186
    h_step_36987 h_step_51794 h_step_27801 h_step_37724 h_step_17595
  have h_step_52857 : aux_sym_388 := aux_sym_8487 k aux_sym_3262 h_step_6365
  have h_step_48729 : AuxNs2968 := aux_sym_6706 k aux_sym_3262 h_step_6365
  have h_step_44148 : AuxNs5089 := aux_sym_1336 k aux_sym_3262 h_step_6365 h_step_48729
  have h_step_8911 : auxDef_122 := aux_sym_2983 k h_step_21251 h_step_23415 h_step_37509 h_step_15563 h_step_36586 h_step_39672
  have h_step_34375 : auxDef_12271 := aux_sym_10860 k h_step_37509 h_step_15563 h_step_36586 h_step_39116 h_step_30716 h_step_52857 h_step_48729 h_step_44148 h_step_17039
  have h_step_48734 : AuxNs5070 := aux_sym_3222 k h_step_37509 h_step_36586 h_step_48729 h_step_56095 h_step_6365
  have h_step_6236 : AuxNs289 := aux_sym_9109 k aux_sym_3262 h_step_22222 h_step_6365 h_step_48729
  exact aux_decl_351 k it h_step_26351 h_step_8800 h_step_8911 h_step_34375 h_step_34325 h_step_25888 h_step_52578 h_step_27336 h_step_48734 h_step_6236 h_step_29632 h_step_9134
    h_step_53390 h_step_39717 h_step_903 h_step_6365

end aux_sym_5167.AuxNs6225.AuxNs18
