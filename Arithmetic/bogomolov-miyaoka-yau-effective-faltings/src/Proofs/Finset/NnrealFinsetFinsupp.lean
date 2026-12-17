import Proofs.Finset.NnrealFinsetEq3

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_30537 : auxDef_2376 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.aux_sym_5632
  have hR := G.fld_761.mean L Ω t hB
  have hV := hM.toAuxStruct159
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.aux_sym_1826 hC hR _ hc, ← hV.aux_sym_1826 hC hR _ hc']
  have two := fun γ => aux_sym_1955 K.skel hβ h2 (γ := γ)
  have f1 := FinsetNs3.aux_sym_2599 S β
  have f2 : S.aux_sym_3399 β ∈ S.aux_decl_114 := (FinsetNs3.aux_sym_2243 S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.aux_sym_2786 β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.aux_lem_4866 (g1 i) ha
  have aux_sym_3129 := (hV.aux_iff_lem_2068 he.le).mp he
  let Z := (hC.fld_2726 Ω F a ha).toFinset
  let ι : aux_sym_9762 L (S.K i) ↪ S.aux_sym_10325 := .sigmaMk (β := fun i => aux_sym_9762 L (S.K i)) i
  let B₀ := (S.aux_decl_114 ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (aux_decl_448 L (M.red i (e • a))).support
  have aux_sym_8407 : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have aux_sym_6691 : ∀ γ : S.aux_sym_10325, γ.1 = i → γ ∈ S.aux_decl_114 ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : aux_decl_108 (M.aux_sym_348 i) a = ∑ γ ∈ B₀.map ι, M.aux_sym_4293 γ a := by
    rw [sum_eq_of_finset_lem_54 _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.sum_eq_lem_143 hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (aux_sym_6691 γ h1 ?_), if_pos h3]
      · refine fun δ hδ aux_sym_8036 => if_neg fun h4 => ?_
        rcases M.aux_sym_5340 h3 h4 with h5 | rfl
        · exact aux_sym_8036 h5
        · exact S.other γ aux_sym_8036 ((aux_sym_8407 _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.aux_decl_114
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.aux_iff_lem_272.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, aux_sym_8407 γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.toAuxStruct285.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.fld_2902 L _ _ aux_sym_3129, AuxNs84.aux_sym_377,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.aux_sym_1826 hC hR P he).trans (aux_sym_171 hC.fld_2726 aux_sym_3129 P).symm
  have aux_sym_7098 : (B₀.map ι).filter (· ∈ S.aux_decl_114) = {S.aux_sym_2786 β, S.aux_sym_2786 (S.aux_sym_3399 β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (aux_sym_8407 γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨aux_sym_6691 _ hi (Finset.mem_union_left _ (S.aux_sym_1375.mpr hβ)), S.aux_sym_1375.mpr hβ⟩
    · exact ⟨aux_sym_6691 _ f1 (Finset.mem_union_left _ (S.aux_sym_1375.mpr f2)), S.aux_sym_1375.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.aux_lem_31969 hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, aux_sym_7098]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.aux_sym_9172 e).symm, S.aux_sym_5386, S.aux_sym_5386]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.aux_sym_5386, add_zero]

end aux_sym_5167.AuxNs6291.AuxNs2339
