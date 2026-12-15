import Proofs.CombinatoricsGraph.CombinatoricsGraphNs342ConvexMeasureLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_23620 : IsArtinGaloisEqPred356 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have hV := hM.toCoreArithmeticNs1792
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.core_arithmetic_eq_lem_3826 hC hR _ hc, ← hV.core_arithmetic_eq_lem_3826 hC hR _ hc']
  have two := fun γ => convex_measure_le_lem_668 K.skel hβ h2 (γ := γ)
  have f1 := CombinatoricsGraphNs1004.combinatorics_graph_mem_lem_86 S β
  have f2 : S.log_eventually_lem_8 β ∈ S.convexMeasureDef_14 := (CombinatoricsGraphNs1004.combinatorics_graph_ne_lem_24 S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.matrix_linear_eq_lem_3368 β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.core_arithmetic_lt_of_matrix_lem (g1 i) ha
  have sumDef_200 := (hV.core_arithmetic_iff_lem_1046 he.le).mp he
  let Z := (hC.val_fld_6160 Ω F a ha).toFinset
  let ι : Place L (S.K i) ↪ S.CoreArithmeticNs3758 := .sigmaMk (β := fun i => Place L (S.K i)) i
  let B₀ := (S.convexMeasureDef_14 ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (core_arithmetic_eq_lem_300 L (M.red i (e • a))).support
  have mvpoly_poly_eq_lem_1986 : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have polynomial_rings_eq_lem_4406 : ∀ γ : S.CoreArithmeticNs3758, γ.1 = i → γ ∈ S.convexMeasureDef_14 ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : witt_subspace_eq_zero_lem (M.CoreArithmeticNs212 i) a = ∑ γ ∈ B₀.map ι, M.card_le_of_mvpoly_poly_lem_20 γ a := by
    rw [sum_mem_lem_710 _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.sum_mem_lem_364 hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (polynomial_rings_eq_lem_4406 γ h1 ?_), if_pos h3]
      · refine fun δ hδ coeff_ne_zero_of_val_lem => if_neg fun h4 => ?_
        rcases M.witt_subspace_eq_lem_1676 h3 h4 with h5 | rfl
        · exact coeff_ne_zero_of_val_lem h5
        · exact S.other γ coeff_ne_zero_of_val_lem ((mvpoly_poly_eq_lem_1986 _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.convexMeasureDef_14
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.core_arithmetic_iff_lem_156.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, mvpoly_poly_eq_lem_1986 γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.toCoreArithmeticNs3360.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.val_fld_6542 L _ _ sumDef_200, SchemesCurvesNs8.deg_ne_lem,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.core_arithmetic_eq_lem_3826 hC hR P he).trans (supp_eq_lem hC.val_fld_6160 sumDef_200 P).symm
  have witt_subspace_eq_lem_2272 : (B₀.map ι).filter (· ∈ S.convexMeasureDef_14) = {S.matrix_linear_eq_lem_3368 β, S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (mvpoly_poly_eq_lem_1986 γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨polynomial_rings_eq_lem_4406 _ hi (Finset.mem_union_left _ (S.artin_galois_ne_zero_lem_92.mpr hβ)), S.artin_galois_ne_zero_lem_92.mpr hβ⟩
    · exact ⟨polynomial_rings_eq_lem_4406 _ f1 (Finset.mem_union_left _ (S.artin_galois_ne_zero_lem_92.mpr f2)), S.artin_galois_ne_zero_lem_92.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.sum_le_lem_1498 hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, witt_subspace_eq_lem_2272]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.inj_bij_eq_lem_2 e).symm, S.prop_fld_1118, S.prop_fld_1118]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.prop_fld_1118, add_zero]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
