import Proofs.Finrank.FinrankNnrealFinsetEq
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_3423 : auxDef_3668 := by
  intro cl ad aux_sym_2765 aux_sym_6762 L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨fun c => ⟨(ad.mean L Ω t ht).residue b c, fun ⟨_, h⟩ => h.le⟩, fun _ _ _ => aux_sym_7087.aux_lem_392,
    fun _ _ _ _ h h' => ⟨h.add h', h.mul h'⟩, fun _ _ _ _ => aux_sym_925 hM, fun i f g n hf hg => ?_,
    fun i _ s f h => (hM.toAuxStruct159.sum_lem_128 s f h).symm, fun β n q => ?_, aux_eq_lem_288 M, finsupp_eq_lem_178 M, fun D₀ => ?_⟩
  · rw [hM.aux_sym_6601 i _ _ hf (by simp [hg]), hM.toAuxStruct159.aux_eq_lem_1979 hg]
  · obtain ⟨h1, -, h0⟩ := aux_sym_2765.vertex L Ω F t ht X b S M hM.pre β.1
    have h2 := (h1 _ (hM.par β).1.2.1 fun c hc => by
      have := (hM.par β).2.1
      by_cases c0 : c = 0
      · simp [hc, c0, β.2.aux_sym_210] at this
      · simp [hc, cl.fld_124 L _ β.2 c c0] at this).2
    have h3 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) = 1 := by
      rw [map_div₀, h2, div_self (by simpa using h0)]
    have h4 : q / X.D (M.par β) ^ n = q / X.D (M.z β.1) ^ n / (X.D (M.par β) / X.D (M.z β.1)) ^ n := by
      rw [div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero _ h0)]
    have h5 := (aux_sym_6762 L Ω F t ht hg X b S M hM).1 β.1 _ (hM.par β).1.2.1
    rw [AuxStruct121.aux_sym_8801, zpow_one] at h5
    rw [h4]
    refine ⟨by rw [map_div₀, map_zpow₀, h3, one_zpow, div_one, AuxStruct121.aux_sym_4658], fun hq => ?_⟩
    rw [hM.toAuxStruct159.aux_eq_lem_15086 hq (by rw [map_zpow₀, h3, one_zpow]), hM.toAuxStruct159.aux_eq_lem_1979 h3, h5]
    rfl
  · have : ∀ i, ∃ x, (M.sp x).1 = i ∧ M.sp x ∉ S.aux_decl_114 ∧ x ∉ D₀ := fun i => by
      obtain ⟨P, hP, hP'⟩ := (S.aux_lem_29640 cl.fld_2430 i).exists_notMem_finite
        ((D₀.image M.sp).finite_toSet.preimage (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i)) (i := i)).injOn)
      obtain ⟨x, hx⟩ := hM.aux_sym_6565 ⟨i, P⟩
      have hx : M.sp x = ⟨i, P⟩ := hx.elim id fun h => h.trans (S.aux_iff_lem_272.1 hP)
      exact ⟨x, by rw [hx], hx ▸ hP, fun h => hP' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, h, hx⟩))⟩
    choose y h1 h2 h3 using this
    refine ⟨Finset.univ.image y, ⟨?_, by simpa using h2, fun i => ⟨y i, by simp, h1 i⟩⟩,
      Finset.disjoint_right.2 (by simpa using h3)⟩
    intro x hx x' hx' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← h1 i, h, h1 j]

end aux_sym_5167.AuxNs6291.AuxNs253
